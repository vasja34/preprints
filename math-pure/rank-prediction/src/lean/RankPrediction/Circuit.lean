module

public import RankPrediction.Budget

@[expose] public section
noncomputable section
namespace RankPrediction

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice
open Filter Topology

variable {L : Type*} [CompleteRankLattice L]

theorem half_pair (A B : L) (full : val (⊤ : L) = 1)
    (a : val A = 1/2) (b : val B = 1/2) (clean : A ⊓ B = ⊥) : A ⊔ B = ⊤ := by
  have h := val_sup_add_val_inf A B
  rw [clean, CompleteRankLattice.val_bot] at h
  by_contra bad
  have smaller := strict (lt_top_iff_ne_top.mpr bad)
  linarith

theorem two_tests {d h : ℝ} (at_y : 2*h ≤ d/4) (at_zero : 2*h ≤ 4*h - d/4) :
    d = 8*h := by linarith

theorem ordered_cost (upper lower : ℕ → L) (extra : L) (m : ℕ)
    (step : ∀ i < m, lower i ≤ upper i) :
    ∑ i ∈ Finset.range m, (val (upper i ⊔ extra) - val (lower i ⊔ extra)) ≤
      ∑ i ∈ Finset.range m, (val (upper i) - val (lower i)) := by
  apply Finset.sum_le_sum
  intro i hi
  have t := strict.monotone (inf_le_inf_right extra (step i (Finset.mem_range.mp hi)))
  linarith [val_sup_add_val_inf (upper i) extra, val_sup_add_val_inf (lower i) extra]

theorem height_limit (b E : ℕ → ℝ) (C target : ℝ)
    (lim : Tendsto b atTop (𝓝 target)) (rem : Tendsto E atTop (𝓝 0))
    (charge : ∀ m : ℕ, 0 < m → b m ≤ C + E m) : target ≤ C := by
  have h := le_of_tendsto_of_tendsto lim (tendsto_const_nhds.add rem)
    (eventually_atTop.2 ⟨1, fun m hm => charge m hm⟩)
  simpa using h

theorem restrict_chart {ι : Type*} (s : Finset ι) (small big : ι → L) (h : ι → ℝ)
    (sub : ∀ i ∈ s, small i ≤ big i) (pos : ∀ i ∈ s, 0 ≤ h i) {c : ℝ}
    (bound : ∑ i ∈ s, val (big i)*h i ≤ 5*c) :
    ∑ i ∈ s, (2*val (small i))*h i ≤ 10*c := by
  have g : ∑ i ∈ s, val (small i)*h i ≤ ∑ i ∈ s, val (big i)*h i :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (strict.monotone (sub i hi)) (pos i hi)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  linarith

theorem negative_norm {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hs : s.Nonempty)
    (neg : ∀ i ∈ s, x i < 0) : 1 < ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s notin ih =>
    have a : 1 < 1 - x i := by linarith [neg i (Finset.mem_insert_self i s)]
    rw [Finset.prod_insert notin]
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      simpa using a
    have b := ih h (fun j hj => neg j (Finset.mem_insert_of_mem hj))
    exact one_lt_mul_of_lt_of_le a b.le

theorem forbidden_root {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hs : s.Nonempty)
    (neg : ∀ i ∈ s, x i < 0) (unit : |∏ i ∈ s, (1 - x i)| = 1) : False := by
  linarith [negative_norm s x hs neg, le_abs_self (∏ i ∈ s, (1 - x i))]

end RankPrediction
