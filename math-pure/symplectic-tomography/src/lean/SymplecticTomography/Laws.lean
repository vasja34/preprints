import SymplecticTomography.Marked

/-! Calibration on a single normal coordinate and on a uniform bearing.
These are scalar probability identities, with no joint law imposed. -/
noncomputable section
open Real Set Matrix MeasureTheory ProbabilityTheory

namespace SymplecticTomography

theorem normal_cut {e : ℝ} (he : 0 < e) :
    normal.real {t : ℝ | 1 ≤ √e * t} = tailRank e := by
  have h : {t : ℝ | 1 ≤ √e * t} = Ici (√e)⁻¹ := by
    ext t
    rw [mem_ofPred_eq,mem_Ici,← one_div,div_le_iff₀ (sqrt_pos.mpr he),mul_comm]
  rw [h, ← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic, measureReal_compl measurableSet_Iic,
    tailRank,ite_eq_left he,Phi,cdf_eq_real]
  simp [measureReal_def]

def bearings (θ : ℝ) :=
  {t ∈ Ioo (-(π/2)) (3*π/2) | 0 ≤ cos t ∧ 0 ≤ cos (t-θ)}

theorem wedge_length {θ : ℝ} (h : θ ∈ Icc 0 π) :
    volume.real (bearings θ) = π - θ := by
  obtain ⟨ha,hb⟩ := h
  have hin : Ioo (θ-π/2) (π/2) ⊆ bearings θ := by
    rintro t ⟨ht,hu⟩
    refine ⟨⟨by linarith,by linarith [pi_pos]⟩,cos_nonneg_of_mem_Icc ⟨by linarith,hu.le⟩,
      cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩⟩
  have hout : bearings θ ⊆ Icc (θ-π/2) (π/2) := by
    rintro t ⟨⟨ht,hu⟩,hx,hy⟩
    constructor
    · by_contra! hneg
      have hp := cos_pos_of_mem_Ioo (x := t-θ+π) ⟨by linarith,by linarith⟩
      rw [cos_add_pi] at hp
      linarith
    · by_contra! hneg
      have hp := cos_pos_of_mem_Ioo (x := t-π) ⟨by linarith,by linarith⟩
      rw [cos_sub_pi] at hp
      linarith
  have hz : volume (bearings θ) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (measure_mono hout)
  have hl := measureReal_mono (μ := volume) hin hz
  have hr := measureReal_mono (μ := volume) hout
  rw [volume_real_Ioo,max_eq_left (by linarith)] at hl
  rw [volume_real_Icc,max_eq_left (by linarith)] at hr
  linarith

theorem bearing_cut (c : ℝ) :
    volume.real (bearings (arccos c)) / (2*π) = sector c := by
  rw [wedge_length ⟨arccos_nonneg _,arccos_le_pi _⟩]; rfl

theorem positive_scaled {α : Type} [Fintype α] {A : Sq α} (v : Vec α) (c : ℝ) :
    energy v (c • A) = c * energy v A := by
  simp [energy,pair,Matrix.smul_mulVec,dotProduct_smul]

theorem common_scale {α : Type} [Fintype α] (A : Sq α) (x y : Vec α) {c : ℝ} (hc : 0 < c) :
    overlap x y (c • A) = overlap x y A := by
  have he : pair (c • A) x y = c * pair A x y := by
    simp [pair,Matrix.smul_mulVec,dotProduct_smul]
  have hr : corr x y (c • A) = corr x y A := by
    simp only [corr,he,lengthOf,positive_scaled,Real.sqrt_mul hc.le]
    rw [mul_mul_mul_comm (√c) _ (√c),← sq,sq_sqrt hc.le,mul_div_mul_left _ _ hc.ne']
  simp only [overlap,hr]

theorem axes_insufficient {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {G : Form ι} (hg : G ∈ model ι) :
    ∃ H ∈ model ι, H ≠ G ∧ ∀ i j, axisMeet i j H = axisMeet i j G := by
  let a : Vec ι := fun _ => 2
  have hp (i) : 0 < a i := by norm_num [a]
  refine ⟨stretch a G,stretch_model hp hg,?_,stretch_angles hp hg⟩
  intro he
  let i := Classical.arbitrary ι
  have ha := congrArg (fun X : Form ι => X (.inl i) (.inl i)) he
  simp only [stretch_entry,factors,Sum.elim_inl,a] at ha
  linarith [show 0 < G (.inl i) (.inl i) from hg.1.diag_pos]

/-- Consistency check only. This is a syntax of requests with evaluated
numbers. No lattice or ambient geometric object is constructed here. -/
theorem symbolic_oracle {ι : Type} [Fintype ι] [LinearOrder ι] :
    Nonempty (Marking ι (Label ι) (Label ι ⊕ ℝ) (Label ι ⊕ ℝ)) := by
  refine ⟨⟨id, fun v t => if t = 0 then .inl v else .inr (tailRank (v ⬝ᵥ v)),
    fun a b => .inr (overlap (a.elim id (fun _ => 0)) (b.elim id (fun _ => 0)) 1),
    id, Sum.elim (fun _ => 0) id, ?_, ?_⟩⟩
  · intro v; simp
  · intro v w; simp

end SymplecticTomography
