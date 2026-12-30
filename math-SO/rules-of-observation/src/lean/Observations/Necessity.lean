import Observations.Early
import Observations.Budget

/-! Extract a single cut from an arbitrary distinguishing question.
The low-level bound and the change of a factor are theorems of this model. -/
namespace Observations
variable {α : Type} {m k t : Nat} {P : α → Prop} {q : Query α} {M : Menu α}
variable {x y : Obj α}

theorem tighten (h : Allowed P k t q) : Allowed P (min k (2^t)) t q := by
  induction h with
  | top => exact .top
  | neg _ a => exact .neg a
  | both _ _ i j => exact .both i j
  | move d w p _ i => exact .move d w p i
  | @parts a b t _ _ _ _ i j =>
    exact .raise (.parts i j) (by rw [Nat.pow_succ]; omega) (Nat.le_refl _)
  | raise _ l w i =>
    have := Nat.pow_le_pow_right (by decide : 0 < 2) w
    exact .raise i (by omega) w

theorem low_cut (h : Allowed P k t q) (low : x.level < m)
    (e : x.level = y.level) (a : Yes M m q x) (b : ¬ Yes M m q y) :
    Feasible m x.level k t := by
  have le : x.level < min k (2^t) := by
    apply Classical.byContradiction
    intro bad
    have xl : min k (2^t) ≤ size x := by unfold size; omega
    have yl : min k (2^t) ≤ size y := by unfold size; omega
    exact b ((early (M:=M) (N:=M) (m:=m) (tighten h) (by omega)
      (.inl ⟨.inr xl,.inr yl⟩)).mp a)
  exact single_block low (by omega) (by omega)

theorem extract (h : Allowed P k t q) (e : x.level = y.level)
    (a : Yes M m q x) (b : ¬ Yes M m q y) : Feasible m x.level k t := by
  induction h generalizing x y with
  | top => exact False.elim (b trivial)
  | neg _ ih =>
    rw [e]
    exact ih e.symm (Classical.byContradiction b) a
  | @both _ _ q r _ _ i j =>
    by_cases p : Yes M m q y
    · exact j e a.2 (fun z => b ⟨p,z⟩)
    · exact i e a.1 p
  | move d w _ _ ih =>
    exact weaken_cut (ih (congrArg (· + d) e) a b)
      (Nat.le_add_right _ _) (Nat.le_refl _) (Nat.le_refl _)
  | raise _ l t i => exact weaken_cut (i e a b) (Nat.le_refl _) l t
  | parts p r i j =>
    by_cases active : m ≤ x.level
    · obtain ⟨u,v,f,l,r'⟩ := a
      have eq := f.1
      change u.level + v.level = x.level at eq
      obtain ⟨u',eu,hu⟩ := free_child (m:=m) M y v (by omega) (by omega : v.level+u.level = y.level)
      obtain ⟨v',ev,hv⟩ := free_child (m:=m) M y u (by omega) (by omega : u.level+v.level = y.level)
      have il := i eu.symm l (fun t => b ⟨u',v,same_trans (swap_parts _ _) hu,t,r'⟩)
      have jr := j ev.symm r' (fun t => b ⟨u,v',hv,l,t⟩)
      rw [← eq]
      exact join_cut il jr
    · exact low_cut (.parts p r) (by omega) e a b

theorem price_necessary (h : Separates M m P k t x y) (e : x.level = y.level) :
    Feasible m x.level k t := by
  obtain ⟨_,p,a,b⟩ := h
  exact extract p e a b

end Observations
