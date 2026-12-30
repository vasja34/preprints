import Observations.Auxiliary

/-! Both directions, arbitrary surrounding terms and actual cuts. -/
namespace Observations.Presentation
open Deduction Tables
open Name
variable {α : Type} {M : Menu α} {m : Nat} {x y : Term (Name α)}
variable {a b : Obj α}

theorem rule_values (s : Name α) (u : List (Name α))
    (p : Declare M m s u) :
    grade m [s] = grade m u ∧ m ≤ grade m [s] ∧
      State M (lettersOnly [s]) (lettersOnly u) := by
  cases p with
  | markers =>
    obtain ⟨i,j⟩ := marker_data (α:=α) m m
    rw [i,j,show grade (α:=α) m [aux] = m by rfl]
    exact ⟨rfl,Nat.le_refl _,same_word _⟩
  | @packet w h =>
    have g := side_data m w
    change grade m [aux (α:=α)] = grade m ([aux]++w.map side) ∧ m ≤ grade (α:=α) m [aux] ∧
      State M [] (lettersOnly ([aux]++w.map side))
    rw [grade_append,g.1,side_append,g.2,show lettersOnly (α:=α) [aux] = [] from rfl]
    exact ⟨rfl,Nat.le_refl _,(State.packet h).back⟩

theorem projected (hm : 0 < m) (p : Derive (sheet (Declare M m)) x y) :
    Same M m (expand hm x) (expand hm y) := by
  induction p with
  | base e =>
    cases e with
    | exchange x y =>
      rw [expand_join,expand_join]
      exact swap_parts _ _
    | group x y z =>
      simp only [expand_join,plus,Nat.add_assoc,List.append_assoc]
      exact same_refl _
    | @split s u e =>
      obtain ⟨l,h,g⟩ := rule_values s _ e
      exact (high_iff (x:=expand hm (.piece s)) h).mpr ⟨l,g⟩
  | same => exact same_refl _
  | back _ i => exact same_symm i
  | chain _ _ i j => exact same_trans i j
  | wrap c _ i =>
    induction c with
    | hole => exact i
    | left c z u =>
      rw [plug,plug,expand_join,expand_join]
      exact transfer_pair u (same_refl _)
    | right z c u =>
      rw [plug,plug,expand_join,expand_join]
      exact transfer_pair (same_refl _) u

theorem copies_mark (m : Nat) (u : List α) :
    Eqw (Declare M m) (rep m u) (aux :: u.map side) := by
  exact (Eqw.rule Declare.markers).back.extra _

theorem packet_step {p : List α} (q : p ∈ M.packets) :
    Eqw (Declare M m) (rep m p) (rep m []) :=
  (copies_mark _ p).chain ((Eqw.rule (.packet q)).back.chain (copies_mark _ []).back)

theorem reflected (p : Edit M m a b) :
    Eqw (Declare M m) (rep a.level a.side) (rep b.level b.side) := by
  induction p with
  | order e h =>
    rw [e]
    exact .order (List.Perm.append_left _ (h.map side))
  | @erase x y s q high eq sideEq =>
    rw [sideEq,← eq]
    let d := x.level-m
    have l : m+d = x.level := by unfold d; omega
    have f := rep_append (M:=M) (m:=m) m d s y.side
    have g := rep_append (M:=M) (m:=m) m d [] y.side
    rw [l] at f g
    exact f.back.chain (((packet_step q).extra (rep d y.side)).chain g)
  | back _ i => exact i.back
  | chain _ _ i j => exact i.chain j

theorem raw_bridge (hm : 0 < m) :
    Derive (sheet (Declare M m)) x y ↔ Same M m (expand hm x) (expand hm y) := by
  refine ⟨projected hm,fun h => ?_⟩
  apply (list_bridge (nonempty_rule hm)).mpr
  exact (normalize M m (letters x)).chain
    ((reflected ((actual_paths hm).mp h)).chain (normalize M m (letters y)).back)

theorem splits_exactly (hm : 0 < m) :
    Same M m (plus a b) (expand hm x) ↔
    ∃ s t, expand hm s = a ∧ expand hm t = b ∧ Derive (sheet (Declare M m)) (.add s t) x := by
  constructor
  · intro p
    obtain ⟨u,i⟩ := represents hm a
    obtain ⟨v,j⟩ := represents hm b
    exact ⟨u,v,i,j,(raw_bridge hm).mpr (by rw [expand_join,i,j]; exact p)⟩
  rintro ⟨u,v,rfl,rfl,d⟩
  have t := (raw_bridge hm).mp d
  rwa [expand_join] at t

end Observations.Presentation
