module

public import IndependentGroups.Payment

@[expose] public section
noncomputable section
namespace IndependentGroups


def perfect (n q : ℝ) := if q ≤ 1/n then 1-(n-1)*q else q

theorem perfect_floor {n : ℝ} (hn : 1 < n) (q : ℝ) :
    1/n ≤ perfect n q := by
  have nz : 0 < n := by linarith
  have e : n * (1/n) = 1 := by field_simp
  unfold perfect
  split
  · rename_i h
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (sub_nonneg.mpr h)]
  · linarith

theorem only_minimum {n q : ℝ} (hn : 1 < n) : perfect n q = 1/n ↔ q = 1/n := by
  have nz : 0 < n := by linarith
  have e : n * (1/n) = 1 := by field_simp
  unfold perfect
  split
  · constructor
    · intro h
      by_contra ne
      have eq : (n-1) * (q-1/n) = 0 := by linarith
      exact (mul_ne_zero (by linarith : n-1 ≠ 0) (sub_ne_zero.mpr ne)) eq
    · rintro rfl
      linarith
  · exact Iff.rfl

theorem backwards {n scale leftPart rightPart : ℝ}
    (whole : scale * (leftPart + rightPart) = 1-1/n) :
    1-scale*leftPart = 1/n+scale*rightPart := by linarith

variable {ι γ : Type*}

theorem angle_average (G : Finset γ) (s : Finset ι)
    (v : ι → ℝ) (w : γ → ℝ) (I : γ → Finset ι)
    (pos : ∀ j ∈ G, 0 ≤ w j)
    (tested : ∀ j ∈ G, ∑ i ∈ I j, v i ≤ 1)
    {a : ℝ} (multiplicity : ∑ j ∈ G, w j * ∑ i ∈ I j, v i = a * ∑ i ∈ s, v i) :
    a * ∑ i ∈ s, v i ≤ ∑ j ∈ G, w j := by
  rw [←multiplicity]
  refine Finset.sum_le_sum (fun j hj => ?_)
  simpa using mul_le_mul_of_nonneg_left (tested j hj) (pos j hj)

theorem tangent_total (s : Finset ι) (v B : ι → ℝ) (u b slope : ℝ)
    (negative : slope ≤ 0) (budget : ∑ i ∈ s, v i ≤ s.card * u)
    (line : ∀ i ∈ s, b + slope * (v i-u) ≤ B i) :
    s.card * b ≤ ∑ i ∈ s, B i := by
  have a := Finset.sum_le_sum line
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ←Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at a
  linarith [mul_nonneg_of_nonpos_of_nonpos negative (sub_nonpos.mpr budget)]

theorem tangent_equality (s : Finset ι) (v B : ι → ℝ) (u b slope : ℝ)
    (negative : slope ≤ 0) (budget : ∑ i ∈ s, v i ≤ s.card * u)
    (line : ∀ i ∈ s, b + slope * (v i-u) ≤ B i)
    (strictLine : ∀ i ∈ s, v i ≠ u → b + slope * (v i-u) < B i)
    (eq : ∑ i ∈ s, B i = s.card * b) : ∀ i ∈ s, v i = u := by
  intro i hi
  by_contra e
  have a := Finset.sum_lt_sum line ⟨i,hi,strictLine i hi e⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ←Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at a
  linarith [mul_nonneg_of_nonpos_of_nonpos negative (sub_nonpos.mpr budget)]

theorem group_size {n m q b D : ℝ} (hq : 0 < q)
    (hm : 0 < m) (small : m < n) (paid : m*b+(n-m)*q ≤ m*D) : b < D := by
  nlinarith [mul_pos (sub_pos.mpr small) hq]

end IndependentGroups
