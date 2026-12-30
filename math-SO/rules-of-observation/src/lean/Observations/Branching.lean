import Observations.Buffer

/-! A cyclic descendant component must branch under the simultaneous
positive-period hypothesis. The proof uses a local conserving reader. -/
namespace Observations.Tables
variable {α : Type} {T : Book α} {v u : α}

def Returns (T : Book α) (v : α) := ∃ x ∈ T.children v, Down T x v
def Doubles (T : Book α) (v : α) := Covered (Decl T) [v] [v,v]

theorem lead_back (h : Returns T v) (e : Down T u v) :
    ∃ x ∈ T.children u, Down T x v := by
  cases e with
  | root => exact h
  | go g p => exact ⟨_,g,p⟩

theorem cover_list (h : Doubles T v) {s : List α} (e : Spanned T v s) :
    Covered (Decl T) [v] s := by
  induction s with
  | nil => exact ⟨[v],same _⟩
  | cons x s i =>
    have a := can_expose (e x (by simp))
    have g := i (fun z p => e z (by simp [p]))
    exact cover_chain h (cover_both a g)

theorem two_descendants {x y : α} (h : Down T v u)
    (l : Covered (Decl T) (T.children u) [x,y]) (a : Down T x v) (b : Down T y v) :
    Doubles T v := by
  have e := cover_chain (can_expose h) (covers (Eqw.rule (x:=u) rfl))
  exact cover_chain (cover_chain e l) (cover_both (can_expose a) (can_expose b))

theorem one_returns (cyc : Returns T v) (no : ¬Doubles T v)
    (r : α → Int) (test : ∀ x, (Down T x v → r x = 1) ∧ (¬Down T x v → r x = 0))
    (p : Down T v u) : total (T.children u) r = r u := by
  by_cases e : Down T u v
  · obtain ⟨x,h,q⟩ := lead_back cyc e
    obtain ⟨s,t,l⟩ := List.append_of_mem h
    have m : (T.children u).Perm (x :: (s ++ t)) := by rw [l]; exact List.perm_middle
    have z : total (s ++ t) r = 0 := by
      apply total_zero
      intro y f
      apply (test y).2
      intro b
      obtain ⟨w,g⟩ := extract_piece (S:=Decl T) f
      have k : Covered (Decl T) (T.children u) [x,y] :=
        ⟨w,(Eqw.order m).chain (in_front [x] g)⟩
      exact no (two_descendants p k q b)
    rw [total_perm m,total_cons,z,(test x).1 q,(test u).1 e,Int.add_zero]
  rw [(test u).2 e]
  exact total_zero (fun z g => (test z).2 (fun a => e (.go g a)))

variable [DecidableEq α] {d : Nat}

theorem weighted_number (T : Book α) (s : List α) (r : α → Int) :
    dot T.nodes r (number s) = total s r := by
  induction s with
  | nil => exact dot_null _ (by simp [number])
  | cons x s i =>
    have e : number (x::s) = fun j => unitAt x j + number s j := by
      funext j
      exact (number_add [x] s j).trans (by rw [number_one])
    rw [e,dot_add,dot_unit T.nodup (T.all x),i,total_cons]

theorem local_dual (h : Kills T d) (hd : 0 < d) (v : α) (r : α → Int)
    (q : ∀ x, Down T v x → total (T.children x) r = r x) : r v = 0 := by
  obtain ⟨w,e⟩ := h v
  have support := localized h hd e
  let f (x i : α) := w x * (r i * row T i x)
  have a (x : α) : total T.nodes (f x) = 0 := by
    unfold f
    rw [total_scale]
    by_cases p : Down T v x
    · change w x * dot T.nodes r (fun i => unitAt x i - number (T.children x) i) = 0
      rw [dot_sub,dot_unit T.nodup (T.all x),weighted_number,q x p,Int.sub_self,Int.mul_zero]
    rw [support x p,Int.zero_mul]
  have meet (i : α) :
      total T.nodes (fun x => f x i) = d * (r i * unitAt v i) := by
    have z : total T.nodes (fun x => f x i) = r i * dot T.nodes (row T i) w := by
      rw [dot_comm,dot,← total_scale]
      exact total_congr fun x _ => Int.mul_left_comm _ _ _
    rw [z,e,Int.mul_left_comm]
  have double := total_flip T.nodes T.nodes f
  have l : total T.nodes (fun x => total T.nodes (f x)) = 0 := total_zero (fun x _ => a x)
  rw [l,total_congr (s:=T.nodes) (fun i _ => meet i),total_scale] at double
  change 0 = (d:Int) * dot T.nodes r (unitAt v) at double
  rw [dot_unit T.nodup (T.all v)] at double
  exact (Int.mul_eq_zero.mp double.symm).resolve_left (by omega)

theorem branches (h : Kills T d) (hd : 0 < d) (cyc : Returns T v) : Doubles T v := by
  classical
  apply Classical.byContradiction
  intro no
  let r (x : α) : Int := if Down T x v then 1 else 0
  have test (x : α) : (Down T x v → r x = 1) ∧ (¬Down T x v → r x = 0) :=
    ⟨fun l => ite_eq_left l,fun l => ite_eq_right l⟩
  have g := local_dual h hd v r (fun _ => one_returns cyc no r test)
  rw [(test v).1 (.root _)] at g
  cases g

end Observations.Tables
