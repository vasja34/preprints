import NoisyTomography.Purity

/-! A positive Frobenius margin whenever the penalty is strictly supercritical. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

open scoped Matrix.Norms.Elementwise
variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

def Margin (V : μ → Label ι) (l k : ℝ) :=
  0 < k ∧ ∀ X : Form ι, Xᵀ = X → k*froSq X ≤ quadratic V l X X

def shell (ι : Type) [Fintype ι] := {X : Form ι | Xᵀ = X ∧ froSq X = 1}

theorem shell_compact (ι : Type) [Fintype ι] : IsCompact (shell ι) := by
  have c : Continuous (fun D : Form ι => froSq D) := by unfold froSq; fun_prop
  apply (isCompact_closedBall (0 : Form ι) 1).of_isClosed_subset
  · exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (isClosed_eq c continuous_const)
  intro X hx
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  intro i j
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← hx.2]
  exact fro_entry X _ _

omit [LinearOrder ι] in
theorem normalize_shell (hx : Xᵀ = X) (ne : X ≠ 0) :
    (√(froSq X))⁻¹ • X ∈ shell ι := by
  have p := (fro_nonneg X).lt_of_ne (Ne.symm (mt fro_eq.mp ne))
  refine ⟨by rw [transpose_smul,hx],?_⟩
  rw [froSq,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,← froSq,← mul_assoc,← sq,inv_pow,Real.sq_sqrt p.le,
    inv_mul_cancel₀ p.ne']

theorem margin_exists (h : Sharp V γ) (hl : γ < l) :
    ∃ k : ℝ, Margin V l k ∧ ∃ D ∈ shell ι, quadratic V l D D = k := by
  obtain ⟨Z,hz⟩ := h.flat
  have ne : Z ≠ 0 := by
    intro e
    have u := hz.2.2
    simp [e,values,energy,pair,normSq] at u
  have c : Continuous (fun D : Form ι => quadratic V l D D) := by
    have v := continuous_values V
    unfold quadratic B turn dotProduct
    fun_prop
  obtain ⟨D,hd,hm⟩ := (shell_compact ι).exists_isMinOn ⟨_,normalize_shell hz.1 ne⟩ c.continuousOn
  have dn : D ≠ 0 := fun e => zero_ne_one ((fro_eq.mpr e).symm.trans hd.2)
  refine ⟨_,⟨h.definite hl hd.1 dn,fun X hx => ?_⟩,D,hd,rfl⟩
  by_cases e : X = 0
  · rw [fro_eq.mpr e,mul_zero]
    exact (h.admissible hl.le).lower X hx
  have p := (fro_nonneg X).lt_of_ne (Ne.symm (mt fro_eq.mp e))
  have b : quadratic V l D D ≤ quadratic V l ((√(froSq X))⁻¹ • X) ((√(froSq X))⁻¹ • X) :=
    hm (normalize_shell hx e)
  rw [quad_scale,quad_comm _ _ _ X,quad_scale,← mul_assoc,← sq,inv_pow,Real.sq_sqrt p.le,
    ← div_eq_inv_mul] at b
  exact (le_div_iff₀ p).mp b

theorem restored_anchor (hx : Fits V l y X) (hg : G ∈ model ι) (h : Sharp V γ) (hl : γ ≤ l)
    {k : ℝ} (hm : Margin V (2*l) k) :
    k*froSq (restore X-G) ≤ 2*(2*l/√(2*l-γ) * size (y-values V G))^2 := by
  have b := (hx.pure_gains hg h hl).2
  have u := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
  have e : (X-G)ᵀ = X-G := by rw [transpose_sub,symmetric hx.1,symmetric hg.1]
  rw [Real.sq_sqrt ((h.admissible (by linarith [h.pos] : γ ≤ 2*l)).lower _ e)] at u
  have cmp := (restore_compare (symmetric hx.1) (symmetric hg.1)).2
  rw [fixes_pure hg] at cmp
  linarith only [u,hm.2 _ e,mul_le_mul_of_nonneg_left cmp hm.1.le]

end NoisyTomography
