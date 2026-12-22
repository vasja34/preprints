-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.PullEqFam
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SubStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def subSaturatedFamilies (z : M.F) (q : ℕ) : L2Filtration (M.Sub (Fin q)) := subIntegralFinsetSumMeasureBotUnique fun i : Fin q => z.shift (i : ℕ)
def mulEqPrime (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := piSubspace fun i : Fin (2 * R) => z.step (R - i)

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M)
def matrixLimUnder (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal g (2 * R) ⊓ mulEqPrime z R) - R * 𝔟.rank
def isIntegralToSubring (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (conePairing (subSaturatedFamilies z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) - conePairing (subSaturatedFamilies (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))) / q
def oneLeValuation (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.supportMemIdeal g (2 * R + 1) ⊓ piSubspace fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (coordImpl K _ j) ⊔ z.step (R - j + 1)
end SaturatedFamily

def SaturatedFamily.subSaturatedFiltration (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : TopIntSmulSubData M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.oneLeValuation g c.z c.R j ⊓ c.z'.step (j - c.R)

structure SaturatedFiltration (M : FiniteMassSubmoduleSystem.{0} K) where
  step : ℝ → SaturatedFamily M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).HasFiniteDegree
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = SaturatedFamily.const ⊤
  high : ∃ a, step a = SaturatedFamily.const ⊥

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M)
theorem step_gt {L : Type*} [CompleteRankLattice L] (f : SaturatedFamily M → L) (hf : Monotone f) (ht : f (SaturatedFamily.const ⊤) = ⊤)
    (hb : f (SaturatedFamily.const ⊥) = ⊥) : IsL2Filtration fun a => f (c.step a) := by
  refine IsL2Filtration.low_int (fun a b h => hf (c.anti h)) (fun a => ?_) ?_ ?_
  · obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
  · obtain ⟨a, h⟩ := c.low; exact ⟨a, by rw [h, ht]⟩
  · obtain ⟨a, h⟩ := c.high; exact ⟨a, by rw [h, hb]⟩
theorem step_gt_saturated_hull (p : K × K) : IsL2Filtration fun a => (c.step a).fiber p :=
  c.step_gt (·.fiber p) (fun _ _ h => SaturatedFamily.i_sup_mono_submodule_system_le h p) (SaturatedFamily.const_eq_s _ p) (SaturatedFamily.const_eq_s _ p)
def fiber (p : K × K) : M.F := (c.step_gt_saturated_hull p).toL2Filtration
theorem step_gt_saturated_filtration (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : IsL2Filtration fun a => (c.step a).supportMemIdeal g q :=
  c.step_gt (·.supportMemIdeal g q) (fun _ _ h => SaturatedFamily.i_sup_mono_submodule_system_le_pull_eq_fam h g q) ((SaturatedFamily.const_identity _ hg q).trans sub_eq_top)
    ((SaturatedFamily.const_identity _ hg q).trans sub_eq_bot_integral_finset_sum_measure_bot_unique)
def supportMemIdeal (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : L2Filtration (M.Sub (Fin q)) := (c.step_gt_saturated_filtration g hg q).toL2Filtration
def ringHomEqSupport : ℝ := ∫ a, (c.step a).degree
def limUnderCofinite : ℝ := limUnder cofinite fun s : K => conePairing (c.fiber (s, 1)) (c'.fiber (s, 1))
def matrixStep : ℝ := √(c.limUnderCofinite c + c'.limUnderCofinite c' - 2 * c.limUnderCofinite c')
def matrixLimUnder (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).matrixLimUnder g z R - if a < 0 then z.firstMoment else 0)
def isIntegralToSubring (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).isIntegralToSubring g z - if a < 0 then z.firstMoment else 0)
end SaturatedFiltration

end BinaryForms
end ArithmeticProofFramework
