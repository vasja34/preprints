module

public import LocalHilbert.Families

/-! Compare a prescribed subspace with its own distribution of short moves. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical
variable {k : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
variable {T : R →+ Mat k}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def probe (f : Mat k → H) (D : Mat k) :=
  ∑ u : Vec k, ∑ v : Form k, hit (v u) * energy f (D*dyad u v)

theorem probe_diagonal (f : Mat k → H) (D : Mat k) :
    (Fintype.card (Mat k) : ℝ) * probe f D =
      ∑ B, changes (B*D) * (4*‖transform f B‖^2) := by
  unfold probe changes
  simp_rw [mul_sum]
  conv_rhs =>
    enter [2,B]
    rw [sum_mul]
    enter [2,u]
    rw [sum_mul]
  rw [sum_comm (f := fun B u => ∑ v : Form k, hit (v u) *
    hit (tr (B*D * dyad u v)) * (4 * ‖transform f B‖ ^ 2))]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (f := fun B v => hit (v u) * hit (tr (B*D * dyad u v)) *
    (4 * ‖transform f B‖ ^ 2))]
  apply sum_congr rfl
  intro v _
  rw [mul_left_comm,diagonal,mul_sum]
  simp only [mul_assoc]


omit [InnerProductSpace ℝ H] in
theorem probe_equiv (e : Vec k ≃ₗ[Bit] Vec k) (f : Mat k → H) :
    probe f e.toLinearMap = shortEnergy (f ∘ post e) := by
  unfold probe shortEnergy
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have he : energy (f ∘ post e) (dyad u v) = energy f (post e (dyad u v)) := by
    unfold energy
    simp only [Function.comp_apply,post_add]
    exact Equiv.sum_comp (perm e) (fun B => dist (f (B+post e (dyad u v))) (f B)^2)
  rw [he]
  rfl

omit [InnerProductSpace ℝ H] in
theorem probe_bound (hT : Free T) {f : Mat k → H} {b : ℝ} (hs : Short f b) :
    ∑ a, probe f (T a) ≤ (width R-1)*(weight k*((Fintype.card (Mat k) : ℝ)*b)) := by
  rw [←nz_sum, sum_mul]
  apply sum_le_sum
  intro a _
  by_cases ha : a=0
  · simp [ha,probe,energy,nz]
  obtain ⟨e,h⟩ := hT a ha
  rw [nz,ite_eq_right ha,one_mul,h,probe_equiv]
  apply short_bound
  intro A X hr
  simp only [Function.comp_apply,post_add]
  exact hs _ _ ((post_rank e X).trans hr)
theorem family_compare (hT : Free T) (f : Mat k → H) :
    budget R k * (∑ a, energy f (T a)) ≤ width R/2 * (∑ a, probe f (T a)) := by
  have hn : 0 < (Fintype.card (Mat k) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm,mul_left_comm (Fintype.card (Mat k):ℝ) (width R/2),mul_sum,
    mul_sum (s:=univ) (a:=(Fintype.card (Mat k):ℝ))]
  simp_rw [diagonal,probe_diagonal]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ)
    (f:=fun a B => changes (B*T a) * (4*‖transform f B‖^2)),mul_sum,mul_sum]
  apply sum_le_sum
  intro B _
  rw [←sum_mul,←sum_mul,←mul_assoc,←mul_assoc (width R/2)]
  exact mul_le_mul_of_nonneg_right (spectrum_bound hT B) (by positivity)

theorem family_mean [Nontrivial R] (hT : Free T) {f : Mat k → H} {b : ℝ} (hs : Short f b) :
    ∑ a, energy f (T a) ≤ (width R-1) * Fintype.card (Mat k) * (factor R k * b) := by
  apply le_of_mul_le_mul_left _ (budget_pos R k)
  have hm := width_pos R
  apply (family_compare hT f).trans
  apply (mul_le_mul_of_nonneg_left (probe_bound hT hs) (by positivity : 0 ≤ width R/2)).trans
  apply le_of_eq
  rw [show width R/2 * ((width R-1)*(weight k*(Fintype.card (Mat k)*b))) =
    (width R/2 * weight k) * ((width R-1)*Fintype.card (Mat k)*b) by ring,←factor_key]
  ring

end LocalHilbert
