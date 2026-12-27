import NoisyTomography.Certificate

/-! Diagonalize only the small matrix of squared symplectic pairings. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

variable [DecidableEq μ] {H : Sq μ}

def spectralFloor (H : Sq μ) (γ : ℝ) :=
  (∀ v : Vec μ, -γ * normSq v ≤ pair H v v) ∧
    ∃ u : Vec μ, normSq u = 1 ∧ pair H u u = -γ

theorem eigen_floor (hs : H.IsHermitian) (i : μ)
    (hi : ∀ j, hs.eigenvalues i ≤ hs.eigenvalues j) :
    spectralFloor H (-hs.eigenvalues i) := by
  let U : Sq μ := hs.eigenvectorUnitary
  have hu : U * Uᵀ = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,U] using
      Unitary.mul_star_self_of_mem hs.eigenvectorUnitary.2
  have hv : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,U] using
      Unitary.star_mul_self_of_mem hs.eigenvectorUnitary.2
  have h0 : H = U * Matrix.diagonal hs.eigenvalues * Uᵀ := by
    have h := hs.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have rot (v : Vec μ) :
      pair H v v = ∑ j, hs.eigenvalues j * ((Uᵀ *ᵥ v) j)^2 := by
    unfold pair
    conv_lhs => rw [h0,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [mulVec_diagonal]
    ring
  constructor
  · intro v
    have n : normSq v = normSq (Uᵀ *ᵥ v) := by
      rw [norm_dot,norm_dot,dotProduct_mulVec _ Uᵀ,vecMul_transpose,mulVec_mulVec,hu,one_mulVec,dotProduct_comm]
    rw [neg_neg,rot,n,normSq,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
  · refine ⟨U *ᵥ axis i,?_,?_⟩
    · rw [norm_dot,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hv,one_mulVec]
      simp [axis]
    · rw [rot,mulVec_mulVec,hv,one_mulVec,neg_neg]
      simp [axis,Pi.single_apply]

omit [Fintype μ] [DecidableEq μ] in
theorem symm_design (V : μ → Label ι) : (M V)ᵀ = M V := by
  ext i j
  change pair (J ι ℝ) (V j) (V i) ^ 2 = pair (J ι ℝ) (V i) (V j) ^ 2
  rw [← B_generators,← B_generators,B_comm]

variable {κ : Type} [Fintype κ] {T : Matrix κ μ ℝ}

theorem floor_is_sharp [Nonempty κ] (hw : witness V T) (hi : M V * H = 1)
    (hf : spectralFloor H γ) : Sharp V γ := by
  have hback := mul_eq_one_comm.mp hi
  constructor
  · classical
    obtain ⟨i⟩ := ‹Nonempty κ›
    let w := Tᵀ *ᵥ axis i
    let v := M V *ᵥ w
    have neg : pair H v v < 0 := by
      have e := hw.2 (axis i) (axis_ne i)
      rw [pair,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose] at e
      change v ⬝ᵥ (H *ᵥ M V *ᵥ w) < 0
      rw [mulVec_mulVec,hback,one_mulVec,dotProduct_comm]
      exact e
    exact neg_neg_iff_pos.mp (neg_of_mul_neg_left ((hf.1 v).trans_lt neg) (Certificate.norm_nonneg _))
  · intro X hx
    have b := residual_pos hw hi hx
    rw [residualForm] at b
    rw [quadratic,← norm_dot]
    linarith only [b,hf.1 (values V X)]
  · obtain ⟨u,hu,hg⟩ := hf.2
    let D := turn (syn V (H *ᵥ u))
    have r : values V D = u := by unfold D; rw [values_syn,mulVec_mulVec,hi,one_mulVec]
    refine ⟨D,turn_symm (syn_symm _ _),?_,by rwa [r]⟩
    have f : B D D = pair H u u := by
      unfold D
      rw [B_self_turn,B_syn_syn,pair,mulVec_mulVec,hi,one_mulVec,dotProduct_comm,pair]
    rw [quadratic,r,f,hg,← norm_dot,hu]
    ring

theorem design_threshold [Nonempty κ] [Nonempty μ] (hw : witness V T) (hi : M V * H = 1) :
    ∃ γ : ℝ, spectralFloor H γ ∧ Sharp V γ := by
  have hs : H.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    have e := congrArg Matrix.transpose hi
    rw [transpose_mul,symm_design,transpose_one] at e
    change Hᵀ = H
    calc Hᵀ = Hᵀ * (M V * H) := by rw [hi,Matrix.mul_one]
         _ = H := by rw [← Matrix.mul_assoc,e,one_mul]
  obtain ⟨i,_,a⟩ := Finset.exists_min_image Finset.univ hs.eigenvalues Finset.univ_nonempty
  have b := eigen_floor hs i (fun j => a j (Finset.mem_univ _))
  exact ⟨_,b,floor_is_sharp hw hi b⟩

end NoisyTomography
