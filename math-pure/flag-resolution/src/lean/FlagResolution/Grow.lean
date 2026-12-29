module

public import FlagResolution.Paths

/-! # Creating a terminal unit and distributing a prescribed amount of doubling -/

@[expose] public section
noncomputable section
namespace FlagResolution.Build
open Finset

variable {n : ℕ} {q t : ℕ → ℝ}
variable (p : Pack (shift q) (shift t) n)

def ratio (q t : ℕ → ℝ) := (q 0 - q 1 - t 0) / q 1

theorem ratio_ok (h : Data q t (n+1)) :
    ratio q t ∈ Set.Icc (0:ℝ) 1 ∧ (ratio q t)*q 1 = q 0 - q 1 - t 0 := by
  have z := h.pos 1 (by omega)
  have a := h.hi 0 (by omega)
  have b := h.lo 0 (by omega)
  unfold ratio
  exact ⟨⟨div_nonneg (by linarith) z.le,(div_le_one z).mpr (by linarith)⟩,
    div_mul_cancel₀ _ z.ne'⟩

abbrev Branch := Option (p.ι ⊕ p.ι)
def route : Branch p → Path (n+1)
  | none => first _
  | some (.inl i) => lift (p.path i) 1 le_rfl (by decide)
  | some (.inr i) => lift (p.path i) 2 (by decide) le_rfl

def split : Branch p → ℝ
  | none => t 0
  | some (.inl i) => (1-ratio q t) * p.mass i
  | some (.inr i) => ratio q t * p.mass i

theorem split_nn (h : Data q t (n+1)) (i : Branch p) : 0 ≤ split p i := by
  obtain ⟨⟨a,b⟩,_⟩ := ratio_ok h
  rcases i with _ | (j | j)
  · exact h.nn 0 (by omega)
  · exact mul_nonneg (sub_nonneg.mpr b) (p.nn j)
  · exact mul_nonneg a (p.nn j)

theorem branches (f : Path (n+1) → ℝ) :
    (∑ i, split p i * f (route p i)) = t 0 * f (first _) +
      ((1-ratio q t) * ∑ i, p.mass i * f (lift (p.path i) 1 le_rfl (by decide)) +
      ratio q t * ∑ i, p.mass i * f (lift (p.path i) 2 (by decide) le_rfl)) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [split,route,mul_assoc,Finset.mul_sum]

theorem height (h : Data q t (n+1)) (j : ℕ) (hj : j ≤ n+1) :
    (∑ i, split p i * (route p i).k j) = q j := by
  rw [branches p (fun z => z.k j)]
  cases j with
  | zero =>
    have eq : (∑ i, p.mass i * ((p.path i).k 0:ℝ)) = q 1 := p.height 0 (by omega)
    have eq2 : (∑ i, p.mass i * ((2*(p.path i).k 0:ℕ):ℝ)) = 2*q 1 := by
      rw [← eq,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    simp only [first,lift,ite_true,one_mul,Nat.cast_one,mul_one,eq2,eq]
    linarith [(ratio_ok h).2]
  | succ j =>
    have e : (∑ i, p.mass i * ((p.path i).k j:ℝ)) = q (j+1) := p.height j (by omega)
    simp only [first,lift,Nat.succ_ne_zero,ite_false,Nat.cast_zero,mul_zero,zero_add,e]
    ring

theorem paid (j : ℕ) (hj : j < n+1) :
    (∑ i, split p i * due ((route p i).k j) ((route p i).k (j+1))) = t j := by
  rw [branches p (fun z => due (z.k j) (z.k (j+1)))]
  cases j with
  | zero =>
    have e (a : ℕ) : due a a = 0 := by
      unfold due
      exact max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) a])
    have f (a : ℕ) : due (2*a) a = 0 := by simp [due]
    simp [first,lift,e,f,show due 1 0 = 1 by simp [due]]
  | succ j =>
    have e : (∑ i, p.mass i * due ((p.path i).k j) ((p.path i).k (j+1))) = t (j+1) :=
      p.paid j (by omega)
    simp only [first,lift,Nat.succ_ne_zero,ite_false,show due 0 0 = 0 by simp [due],
      mul_zero,zero_add,e]
    ring

def grow (h : Data q t (n+1)) : Pack q t (n+1) where
  ι := Branch p
  path := route p
  mass := split p
  nn := split_nn p h
  height := height p h
  paid := paid p

def build : ∀ (n : ℕ) (q t : ℕ → ℝ), Data q t n → Pack q t n
  | 0, _, _, h => root h
  | n+1, _, _, h => grow (build n _ _ (suffix h)) h

end FlagResolution.Build
