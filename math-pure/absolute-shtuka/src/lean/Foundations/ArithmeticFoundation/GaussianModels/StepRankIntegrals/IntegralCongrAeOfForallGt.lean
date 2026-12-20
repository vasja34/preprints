-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.SubmoduleZModConditionYIdentity
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem submodule_system_eq_elim (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : FiniteMassSubmoduleSystem.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → SubmoduleSystem.Sub.isUnitGtElim v (fun k => (a k).elim ⊤ (subGaussianRealSub y)) =
        columnSpan v' fun k => (a' k).elim ⊤ (subGaussianRealSub fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := sub_eq_submodule_system_general_position.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← submodule_system_identity_gaussian_real_sub]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, subGaussianRealSub, hy x hx, L2Filtration.step_eq_bot]
    · simp only [hx, hb, hb.not_ge, subGaussianRealSub, hy x hx, L2Filtration.step_eq_bot, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, SubmoduleSystem.Sub.columnImage,
        SubmoduleSystem.Sub.sub_eq_bot_submodule_system]
      exact (SubmoduleSystem.Sub.matrix_eq_bot _).symm
  · simp [hx, subGaussianRealSub]

theorem tendsto_gt_integral_congr_ae_of_forall_gt {I : Type*} (l : Filter I) (M : I → FiniteMassSubmoduleSystem.{u} ℚ) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteMassSubmoduleSystem.{u} ℚ) (hN : N.mass = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (sumLeMul : ∀ a, ¬Z a → ∀ b, (z a).rankMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      GaussianRealCondition v → Tendsto (fun i => jd v (fun k => y i (a k)) β) l (𝓝 (jd v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (SubmoduleSystem.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (subGaussianRealSub (y i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (SubmoduleSystem.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (subGaussianRealSub z)))) := by
  obtain ⟨v', a', e⟩ := submodule_system_eq_elim.{u} Z v a
  rw [e N z hz]
  refine (tendsto_gt_elim (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => sumLeMul a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : FiniteMassSubmoduleSystem.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem integral_congr_ae_of_forall_gt {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{u} K} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun k => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (y k)) β = jd v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [stepCard, submodule_system_identity_gaussian_real_sub, SubmoduleSystem.Sub.isUnitGtElim, FiniteMassSubmoduleSystem.cone_eq_app, ← φ.app_column_image, ← φ.app_eq_sup, hφ ρ]

end ArithmeticProofFramework.SubmoduleZModConditionYIdentity
