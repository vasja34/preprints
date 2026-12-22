-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

lemma StarCastGtCondition.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → SubmoduleAddMonoidAlgebraFrame}
    {Ψ : I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : StarCastGtCondition s α Φ) (G : I → (BinaryVector T → ι → F) → BinaryVector T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = adjoinEqTop (b = G i x) * Ψ i x) : StarCastGtCondition (card κ + s) α Ψ :=
  h.mpr_in_proof.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum_identity_bool (G i x) fun _ => Ψ i x

namespace AtTopCondition
variable (𝓛 : MatrixSubmoduleSrcData)

abbrev EvalBallCondition := (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData) × BinaryVector (𝓛.l + 1)
abbrev MatrixSubmoduleZMod := Fin 𝓛.k₀ ⊕ 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1)
abbrev MatrixSubmoduleZModCastSuccVal := Fin (𝓛.H + 1 + 1) × 𝓛.MatrixSubmodule × BinaryVector 𝓛.l
abbrev Ci := Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.MatrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition
abbrev SubringCastSuccVal := (EvalBallCondition 𝓛 ⊕ MatrixSubmoduleZMod 𝓛 ⊕ MatrixSubmoduleZModCastSuccVal 𝓛) ⊕ Ci 𝓛

variable {𝓛}

def submodule_card_power_estimates (p : ShapeKindData 𝓛) (g : BinaryVector 𝓛.T) : Ci 𝓛 → F :=
  Sum.elim (fun k => p.valuationBoundCharTwoMid k.1 g k.2) (Sum.elim (fun k => p.centerInvariant (g, k.1) k.2)
    fun r => adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none))
def inlCons (s : F) (w : BinaryVector 𝓛.T → EvalBallCondition 𝓛 → F) : 𝓛.SubringMvPolynomial := fun g k => w g (.inl k.1, Fin.cons s k.2)
def submoduleCastSuccVal (w : BinaryVector 𝓛.T → EvalBallCondition 𝓛 → F) (a : BinaryVector 𝓛.T × Fin 𝓛.matrixValFrameCellsData) : SubmoduleIdealMvPowerSeries (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def intermediateFieldIdentity (u : BinaryVector 𝓛.T → MatrixSubmoduleZModCastSuccVal 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.SubringMvPolynomial := fun g k => u g (e, k)
def argInl (p : ShapeKindData 𝓛) (w : BinaryVector 𝓛.T → EvalBallCondition 𝓛 → F) (γ : 𝓛.SubalgebraCenterInvariant) (u : BinaryVector 𝓛.T → MatrixSubmoduleZModCastSuccVal 𝓛 → F) (g : BinaryVector 𝓛.T) : SubringCastSuccVal 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (submodule_card_power_estimates p g)

lemma center_invariant_eq_inl (p : ShapeKindData 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule) :
    normedFieldEqNorm (p.centerInvariant o) = (p.matrixSubmoduleSubmodule (o.1, .inl o.2)).elim 0 Fin.val ∧ normedFieldEqNorm (p.centerInvariant o) < 𝓛.H + 1 := by
  have h : (p.matrixSubmoduleSubmodule (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.matrixSubmoduleSubmodule (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : normedFieldEqNorm (p.centerInvariant o) = _ := k_identity (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma matrix_submodule_le_pow {p : ShapeKindData 𝓛} (hp : p.SubringLamCondition) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule | normedFieldEqNorm (p.centerInvariant o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (center_invariant_eq_inl p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def matrixSubmoduleSubring (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.MatrixSubmodule × Fin 𝓛.b ⊕ (𝓛.MatrixSubmodule ⊕ 𝓛.MatrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × BinaryVector 𝓛.l → SubringCastSuccVal 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma arg_inl_eq_submodule [V : Val] {c : ℕ} (hn : 𝓛.MatrixSubmoduleSubmoduleConditionCenterInvariant c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (BinaryVector 𝓛.T → SubringCastSuccVal 𝓛 → F) → SubmoduleAddMonoidAlgebraFrame, SubalgebraVal (c * card 𝓛.MatrixSubmodule * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : ShapeKindData 𝓛, p.SubringLamCondition → ∀ w γ u, Θ (argInl p w γ u) = p.submoduleSumProductFormulas s γ (inlCons s w) (intermediateFieldIdentity u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (BinaryVector 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (matrixSubmoduleSubring s e i), ?_, fun p hp w γ u => ?_⟩
  · refine matrix_in_proof_add_bound.mono (matrix_in_proof_add_bound.comp (f := fun x i => x (matrixSubmoduleSubring s e i)) (SubalgebraVal.lift h1) fun _ => .exists_arithmetic_abelian_heights _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule,
        (fun t => argInl p w γ u o.1 (matrixSubmoduleSubring s e (.inl (o.2, t)))) = p.centerInvariant o := fun _ => rfl
    refine (h2 (fun g i => argInl p w γ u g (matrixSubmoduleSubring s e i)) (by simpa only [hk] using matrix_submodule_le_pow hp hb)
      fun o => by simpa only [hk] using (center_invariant_eq_inl p hb o).2).trans (propext_exacts_eq ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma submodule_identity_cast_succ_val [V : Val] : ∃ Θ : (BinaryVector 𝓛.T → SubringCastSuccVal 𝓛 → F) → SubmoduleAddMonoidAlgebraFrame, SubalgebraVal (2 ^ (𝓛.l + 1) * (𝓛.SubmoduleMatrixCondition + 𝓛.matrixValFrameCellsData)) Θ ∧
    ∀ (p : ShapeKindData 𝓛) w γ u, Θ (argInl p w γ u) = p.submoduleZMod γ (submoduleCastSuccVal w) := by
  have limUnderAtTop : ∀ k : 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1), CompCondition fun x : SubringCastSuccVal 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .exists_arithmetic_abelian_heights _
  have h := submodule_gt fun j : BinaryVector (𝓛.l + 1) => submodule_gt_host
    (submodule_gt fun r : Fin 𝓛.SubmoduleMatrixCondition => submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (.inr (.inr (.inr r)))) (limUnderAtTop (.inr (.inl r), j))
      (limUnderAtTop (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (submodule_gt fun a : Fin 𝓛.matrixValFrameCellsData => submodule_gt_arg_comp (limUnderAtTop (.inr (.inr a), j)) (CompCondition.exists_arithmetic_abelian_heights (.inl (.inl (.inr a, j))))
      (limUnderAtTop (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, matrix_in_proof_add_bound.mono (matrix_in_proof_add_bound.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prod_identity]
  refine propext_exacts_eq (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [argInl, submodule_card_power_estimates, p_iff]

def submonoidEndSubring (c : Fin (𝓛.H + 1)) : 𝓛.SubmonoidEndCenterInvariant ⊕ Bool × 𝓛.SubalgebraValuationSubring → SubringCastSuccVal 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma arg_inl_eq_cast_succ (p : ShapeKindData 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => argInl p w γ u g (submonoidEndSubring c i)) =
    algebraicIndependentAlgebraic (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.castSucc)).1, (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.succ)).1))
      (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.castSucc)).2 (𝓛.toFunSuccAbove c (intermediateFieldIdentity u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end AtTopCondition

end
end ArithmeticProofFramework.DyadicCycleBound
