module

public import ThreeMarks.Rank

@[expose] public section
noncomputable section
namespace ThreeMarks

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


open Finset
variable {ι : Type*}

def totals (s : Finset ι) (w k : ι → ℝ) := ∑ i ∈ s, w i * k i

theorem weighted_identity (s : Finset ι) (w k out loss : ι → ℝ) (d : ℝ)
    (e : ∀ i ∈ s, out i = k i * d - 2 * loss i) :
    totals s w k * d - totals s w out = 2 * totals s w loss := by
  unfold totals
  rw [sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [e i hi]
  ring

theorem budget_interval (s : Finset ι) (w k out loss : ι → ℝ) (d b c : ℝ)
    (e : ∀ i ∈ s, out i = k i * d - 2 * loss i)
    (den : 0 < totals s w k) (paid : totals s w loss ≤ b + c)
    (pos : 0 ≤ totals s w loss) :
    0 ≤ d - totals s w out / totals s w k ∧
    d - totals s w out / totals s w k ≤ 2 * (b+c) / totals s w k := by
  have h := weighted_identity s w k out loss d e
  have q : d - totals s w out / totals s w k = 2 * totals s w loss / totals s w k := by
    rw [← h]
    field_simp
  rw [q]
  exact ⟨div_nonneg (by linarith) den.le, div_le_div_of_nonneg_right (by linarith) den.le⟩

theorem common_ball (d seen t b c radius : ℝ)
    (h : d - seen ≤ 2 * (b+c) / t) (pos : 0 < t)
    (x : b ≤ radius) (y : c ≤ radius) :
    d - seen ≤ 4 * radius / t :=
  h.trans (div_le_div_of_nonneg_right (by linarith) pos.le)

theorem interpolate (d d₀ v v₀ e b c t : ℝ) (pos : 0 < t)
    (r : d ≤ d₀ + e) (s : v₀ ≤ v + e)
    (est : d₀-v₀ ≤ 2*(b+c)/t) :
    d-v ≤ 2*(e+b/t)+2*c/t := by
  have m : 2 * (b+c) / t = 2*(b/t)+2*c/t := by field_simp
  rw [m] at est
  linarith

theorem substitute_cost (d e b t : ℝ) (h : d ≤ 2*e+2*b/t) (pos : 0 < t) :
    (d/2-e)*t ≤ b := by
  have q : d - 2*e ≤ 2*b/t := by linarith
  have r := (le_div_iff₀ pos).mp q
  nlinarith

theorem precision_forces_equality (A B : L)
    (bounds : ∀ ε : ℝ, 0 < ε → ∃ v : ℝ, v ≤ ε ∧ rankDistance A B - v ≤ ε) :
    A = B := by
  have lo : 0 ≤ rankDistance A B :=
    sub_nonneg.mpr (strict.monotone (inf_le_left.trans le_sup_left))
  apply distance_zero
  by_contra hne
  have h := lt_of_le_of_ne lo (Ne.symm hne)
  obtain ⟨v,h1,h2⟩ := bounds (rankDistance A B / 3) (by linarith)
  linarith

theorem fixed_scale (u l x : ℝ) (mass : 0 ≤ u) (upper : u ≤ x) (scale : 1 ≤ l) :
    0 ≤ u * Real.log l ∧ u * Real.log l ≤ x * Real.log l := by
  have a := Real.log_nonneg scale
  exact ⟨mul_nonneg mass a,mul_le_mul_of_nonneg_right upper a⟩

theorem merge_rows (a b : ℝ) (x : 0 ≤ a) (y : 0 ≤ b) :
    Real.log (1 + (a+b)) ≤ Real.log (1+a) + Real.log (1+b) := by
  have p : 0 < 1+a := by linarith
  have q : 0 < 1+b := by linarith
  rw [← Real.log_mul p.ne' q.ne']
  exact Real.log_le_log (by linarith) (by nlinarith)

end ThreeMarks
