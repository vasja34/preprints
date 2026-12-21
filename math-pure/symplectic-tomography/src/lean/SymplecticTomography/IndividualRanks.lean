import SymplecticTomography.Marginals

/-! The whole marginal curve and the impossibility of a decoder from the
collection of these curves, even when all primes are available. -/
noncomputable section
open ArithmeticProofFramework Real Set MeasureTheory ProbabilityTheory
namespace SymplecticTomography.Shtuka
open Quadrant
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    {ι : Type} [Fintype ι] [LinearOrder ι] {z : Columns A ι}

theorem curve (hz : z ∈ inputs A ι) (i : Phase ι) (t : ℝ) :
    layer A p ((z i).step t) = 1 - Phi (t / √(target A z i i)) := by
  rw [marginal A p hz]
  have hg : target A z ∈ model ι := by
    rw [← image A]
    exact Set.mem_image_of_mem _ hz
  let l := lengthOf (target A z) (axis i)
  have hl : 0 < l := length_pos hg.1 (axis_ne i)
  have hsq : l^2 = energy (axis i) (target A z) := length_sq hg.1 _
  have e : Quadrant.along (axis i) (axis i) (target A z) = l := by
    change energy (axis i) (target A z) / l = l
    rw [← hsq,sq,mul_div_cancel_right₀ _ hl.ne']
  have s : across (axis i) (axis i) (target A z) = 0 := by
    rw [across, e, hsq, sub_self, sqrt_zero]
  have equal : prob l l 0 t t = prob l 0 0 t 0 := by
    refine congrArg (fun U => (normal.prod normal).real U) ?_
    ext x
    simp [event]
  have ray : {u : ℝ | t ≤ l * u} = Ici (t/l) := by
    ext u
    rw [mem_ofPred_eq,mem_Ici,div_le_iff₀ hl,mul_comm]
  have diag : √(target A z i i) = l := by simp only [l, lengthOf, energy_axis]
  rw [joint,e,s,diag]
  change prob l l 0 t t = _
  rw [equal,first_only,ray,← measureReal_congr Ioi_ae_eq_Ici,← compl_Iic,
    measureReal_compl measurableSet_Iic,Phi,cdf_eq_real]
  simp [measureReal_def]

theorem falling (hz : z ∈ inputs A ι) (i : Phase ι) :
    StrictAnti (fun t : ℝ => layer A p ((z i).step t)) := by
  intro a b hab
  simp only [curve A p hz]
  have hg : target A z ∈ model ι := by
    rw [← image A]
    exact Set.mem_image_of_mem _ hz
  have hp := length_pos hg.1 (axis_ne i)
  rw [lengthOf,energy_axis] at hp
  exact sub_lt_sub_left (Phi_strict (div_lt_div_of_pos_right hab hp)) _

open Plane in
theorem two_curves {b : ℝ} {v : Columns A I} (hv : v ∈ inputs A I)
    (h : target A v = sample b) (hb : b = 1 ∨ b = -1) (t : ℝ) :
    layer A p ((v x).step t) = 1 - Phi t ∧
    layer A p ((v y).step t) = 1 - Phi (t / √2) := by
  rw [curve A p hv,curve A p hv,h,first,second]
  rcases hb with rfl|rfl <;> norm_num

open Plane in
theorem no_decoder :
    ¬ ∃ f : (Nat.Primes → Phase I → ℝ → ℝ) → ℝ,
      ∀ v ∈ inputs A I, f (fun q i t => layer A q ((v i).step t)) =
        layer A p ((v x).step 0 ⊓ (v y).step 0) := by
  rintro ⟨f,h⟩
  obtain ⟨v,hv,w,hw,_,_,_,he,hr⟩ := unseen A
  have e := congrArg f (funext fun q => funext fun i => funext (he q i))
  rw [h v hv,h w hw,(hr p).1,(hr p).2.1] at e
  norm_num at e

end SymplecticTomography.Shtuka
