module

public import CubicLifts.Separated
public import Mathlib.FieldTheory.Finite.Basic

/-! Diagonal derivatives of a separated two-variable expression.
The entry j,k differentiates the first factor j times and the second k
times before setting both variables equal. Only one entry of each total
order has to be killed. Choosing a central one saves a large common factor. -/

@[expose] public section
namespace CubicLifts.Stepanov
open Polynomial Finset

variable {K : Type} [Field K] {A B T E p n D : ℕ}

abbrev Weights (K : Type) (A B T E : ℕ) := (Box A B → K) × (Box T E → K)

noncomputable def block (F : K[X]) (p u v : ℕ) (a : K) (w : Box A B → K)
    (j k : ℕ) : K[X] :=
  ∑ i, C (w i) * (derivative^[j] (F^u * (X-C a)^i.2.val) *
    derivative^[k] (F^v * (X-C (a^p))^i.1.val))

noncomputable def mixed (F : K[X]) (p n : ℕ) (a z : K) (w : Weights K A B T E)
    (j k : ℕ) : K[X] :=
  block F p 0 n a w.1 j k + C z * block F p n 0 a w.2 j k

theorem block_next (F : K[X]) (p u v : ℕ) (a : K) (w : Box A B → K) (j k : ℕ) :
    derivative (block F p u v a w j k) =
      block F p u v a w (j+1) k + block F p u v a w j (k+1) := by
  simp only [block,map_sum,derivative_C,zero_mul,zero_add,derivative_mul,Function.iterate_succ_apply',
    mul_add,sum_add_distrib]

theorem mixed_next (F : K[X]) (p n : ℕ) (a z : K) (w : Weights K A B T E) (j k : ℕ) :
    derivative (mixed F p n a z w j k) =
      mixed F p n a z w (j+1) k + mixed F p n a z w j (k+1) := by
  simp only [mixed, map_add, derivative_C_mul, block_next, mul_add]
  ring

theorem across_diagonal (M : ℕ → ℕ → K[X]) (h : ∀ j k, derivative (M j k) = M (j+1) k + M j (k+1))
    (centres : ∀ l < D, M ((l+1)/2) (l/2) = 0) :
    ∀ j k, j+k < D → M j k = 0 := by
  suffices all : ∀ l < D, ∀ j ≤ l, M j (l-j) = 0 by
    intro j k hh
    simpa using all (j+k) hh j (by omega)
  intro l
  induction l with
  | zero => intro h₀ j hj; simp [Nat.eq_zero_of_le_zero hj]; exact centres 0 h₀
  | succ l ih =>
    intro hl
    have step (j) (hj : j ≤ l) : M (j+1) (l-j) = 0 ↔ M j (l+1-j) = 0 := by
      have eq := h j (l-j)
      rw [ih (by omega) j hj, map_zero, show l-j+1 = l+1-j by omega] at eq
      constructor
      · intro he; rwa [he,zero_add,eq_comm] at eq
      · intro he; rwa [he,add_zero,eq_comm] at eq
    let b := (l+1+1)/2
    have centre : M b (l+1-b) = 0 := by
      rw [show l+1-b = (l+1)/2 by unfold b; omega]
      exact centres _ hl
    have back (t : ℕ) : t ≤ b → M (b-t) (l+1-(b-t)) = 0 := by
      induction t with
      | zero => simp [centre]
      | succ t ih =>
        intro ht
        have hb : b ≤ l+1 := by unfold b; omega
        apply (step _ (by omega)).mp
        convert ih (by omega) using 2 <;> omega
    have ahead (t : ℕ) : b+t ≤ l+1 → M (b+t) (l+1-(b+t)) = 0 := by
      induction t with
      | zero => intro _; simpa using centre
      | succ t ih =>
        intro ht
        rw [← Nat.add_assoc,show l+1-(b+t+1) = l-(b+t) by omega]
        exact (step _ (by omega)).mpr (ih (by omega))
    intro j hj
    rcases le_total j b with e | e
    · simpa [Nat.sub_sub_self e] using back (b-j) (by omega)
    · simpa [Nat.add_sub_of_le e] using ahead (j-b) (by omega)

theorem order_cost {Q : K[X]} {j : ℕ} (hne : derivative^[j] Q ≠ 0) :
    (derivative^[j] Q).natDegree + j ≤ Q.natDegree := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at hne ⊢
    have e := natDegree_derivative_lt (mt derivative_of_natDegree_zero hne)
    have hh := ih (by intro he; rw [he, map_zero] at hne; contradiction)
    omega

theorem block_degree (F : K[X]) (p u v : ℕ) (a : K) (w : Box A B → K) (j k : ℕ) :
    (block F p u v a w j k).natDegree ≤
      (u+v)*F.natDegree+A+B-2-(j+k) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  by_cases hj : derivative^[j] (F^u * (X-C a)^i.2.val) = 0
  · simp [hj]
  by_cases hk : derivative^[k] (F^v * (X-C (a^p))^i.1.val) = 0
  · rw [hk]; simp
  apply natDegree_mul_le.trans
  have h₁ := (order_cost hj).trans natDegree_mul_le
  have h₂ := (order_cost hk).trans natDegree_mul_le
  rw [natDegree_pow, natDegree_pow, natDegree_X_sub_C, mul_one] at h₁ h₂
  rw [Nat.add_mul]
  omega

theorem mixed_factor (F : K[X]) (p n : ℕ) (a z : K) (w : Weights K A B T E) (j k : ℕ)
    (hk : k ≤ j) : F^(n-j) ∣ mixed F p n a z w j k := by
  apply dvd_add
  · refine Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _)
    exact (pow_dvd_pow F (show n-j ≤ n-k by omega)).trans
      (pow_sub_dvd_iterate_derivative_of_pow_dvd k (dvd_mul_right _ _))
  · apply dvd_mul_of_dvd_right
    refine Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _)
    exact pow_sub_dvd_iterate_derivative_of_pow_dvd j (dvd_mul_right _ _)

end CubicLifts.Stepanov
