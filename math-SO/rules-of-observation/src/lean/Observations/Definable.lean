import Observations.Support

/-! Exact truth sets of single questions, including the depth cutoff.
Finite Boolean unions cost the maximum of their members. -/
namespace Observations
variable {α : Type} {M : Menu α} {P : α → Prop} {m t : Nat}
variable {L : List (List α)} {R : List α → Prop}

def Recognizes (M : Menu α) (m : Nat) (P : α → Prop) (t : Nat) (R : List α → Prop) :=
  ∃ q, Allowed P (m+2) t q ∧ ∀ x : Obj α, x.level = m → (Yes M m q x ↔ R x.side)

def FiniteTest (M : Menu α) (P : α → Prop) (R : List α → Prop) :=
  ∃ L, Permitted P L ∧ ∃ b : Bool, ∀ v, R v ↔ (Named M L v ↔ b = true)

theorem on_one_state (hm : 2 ≤ m) (g : Recognizes M m P t R) {u v : List α}
    (e : State M u v) : R u ↔ R v := by
  obtain ⟨q,_,r⟩ := g
  have p : 0 < m := by omega
  have h : Same M m (atLevel m p u) (atLevel m p v) :=
    (high_iff (Nat.le_refl m)).mpr ⟨rfl,e⟩
  exact (r _ rfl).symm.trans ((respects q h).trans (r _ rfl))

theorem off_list (hm : 2 ≤ m) (g : Recognizes M m P t R) :
    ∃ L, Permitted P L ∧ ∀ u v, ¬Named M L u → ¬Named M L v → (R u ↔ R v) := by
  obtain ⟨q,p,r⟩ := g
  obtain ⟨L,f,d⟩ := supported (M:=M) hm p (Nat.le_refl _)
  have a : 0 < m := by omega
  refine ⟨L,f,?_⟩
  intro u v eu ev
  exact (r (atLevel m a u) rfl).symm.trans ((d _ _ rfl rfl eu ev).trans
    (r (atLevel m a v) rfl))

theorem finite_subset (v : Permitted P L) (a : ∀ u, R u → Named M L u)
    (b : ∀ u v, State M u v → (R u ↔ R v)) :
    ∃ F, Permitted P F ∧ ∀ u, R u ↔ Named M F u := by
  classical
  let keep (w : List α) := decide (∃ u, Home M (u ++ w) ∧ R u)
  refine ⟨L.filter keep,fun w h => v w (List.mem_filter.mp h).1,?_⟩
  intro u
  constructor
  · intro p
    obtain ⟨w,e,h⟩ := a u p
    exact ⟨w,List.mem_filter.mpr ⟨e,decide_eq_true ⟨u,h,p⟩⟩,h⟩
  rintro ⟨w,e,h⟩
  have f : keep w = true := (List.mem_filter.mp e).2
  unfold keep at f
  obtain ⟨z,l,p⟩ := of_decide_eq_true f
  exact (b _ _ (same_point l h)).mp p

theorem finite_necessary (hm : 2 ≤ m) (g : Recognizes M m P t R) : FiniteTest M P R := by
  obtain ⟨L,v,h⟩ := off_list hm g
  by_cases a : ∀ u, R u → Named M L u
  · obtain ⟨F,f,r⟩ := finite_subset v a (fun _ _ e => on_one_state hm g e)
    exact ⟨F,f,true,fun u => by simpa only [iff_true] using r u⟩
  have l : ∀ u, ¬R u → Named M L u := by
    intro u p
    apply Classical.byContradiction
    intro no
    apply a
    intro z g'
    exact Classical.byContradiction fun e => p ((h z u e no).mp g')
  obtain ⟨F,f,r⟩ := finite_subset v l (fun _ _ e => not_congr (on_one_state hm g e))
  exact ⟨F,f,false,fun u => by simp [← r]⟩

theorem singleton_test (hm : 2 ≤ m) (d : m+2 ≤ 2^t)
    (M : Menu α) {w : List α} (v : ∀ a ∈ w, P a) :
    Recognizes M m P t (fun u => Home M (u ++ w)) := by
  obtain ⟨tr,p⟩ := pack ((threshold_cut hm).mpr ⟨Nat.le_refl _,d⟩) (by omega)
  refine ⟨_,.move 0 w v (compile_allowed p P),?_⟩
  intro x e
  rw [← e] at p
  subst m
  exact moved_home M (by omega) p (Nat.le_refl _) w

theorem named_test (hm : 2 ≤ m) (d : m+2 ≤ 2^t)
    (M : Menu α) (v : Permitted P L) : Recognizes M m P t (Named M L) := by
  induction L with
  | nil =>
    refine ⟨.neg .top,.neg (.raise .top (by omega) (Nat.zero_le _)),?_⟩
    intro x _; simp [Yes,Named]
  | cons w L ih =>
    obtain ⟨q,p,z⟩ := singleton_test hm d M (v w (by simp))
    obtain ⟨r,b,y⟩ := ih (fun a e => v a (by simp [e]))
    refine ⟨_,.neg (.both (.neg p) (.neg b)),?_⟩
    intro x e
    rw [Yes,Yes,Yes,Yes,z x e,y x e]
    constructor
    · intro h
      by_cases f : Home M (x.side ++ w)
      · exact ⟨w,by simp,f⟩
      have : Named M L x.side := Classical.byContradiction fun g => h ⟨f,g⟩
      obtain ⟨u,g,a⟩ := this
      exact ⟨u,by simp [g],a⟩
    · rintro ⟨u,g,a⟩ ⟨n,z⟩
      rcases List.mem_cons.mp g with rfl|l
      · exact n a
      exact z ⟨u,l,a⟩

theorem definable (hm : 2 ≤ m) (d : m+2 ≤ 2^t) :
    Recognizes M m P t R ↔ FiniteTest M P R := by
  refine ⟨finite_necessary hm,?_⟩
  rintro ⟨L,v,b,h⟩
  obtain ⟨q,p,e⟩ := named_test hm d M v
  cases b with
  | true => exact ⟨q,p,fun x a => by simpa [h] using e x a⟩
  | false => exact ⟨_,.neg p,fun x a => by simp [Yes,h,e x a]⟩

theorem insufficient_depth (hm : 2 ≤ m) (d : 2^t < m+2) :
    Recognizes M m P t R ↔ ∀ u v, R u ↔ R v := by
  have h : 0 < m := by omega
  constructor
  · rintro ⟨q,p,e⟩ u v
    have s : Near m (min (m+2) (2^t)) (atLevel m h u) (atLevel m h v) :=
      .inl ⟨.inl (Nat.le_refl _),.inl (Nat.le_refl _)⟩
    exact (e _ rfl).symm.trans ((early (tighten p) (by omega) s).trans (e _ rfl))
  intro f
  by_cases a : R []
  · exact ⟨.top,.raise .top (by omega) (Nat.zero_le _),fun x _ => iff_of_true trivial ((f [] _).mp a)⟩
  exact ⟨.neg .top,.neg (.raise .top (by omega) (Nat.zero_le _)),fun x _ =>
    iff_of_false (fun z => z trivial) (fun z => a ((f _ []).mp z))⟩

end Observations
