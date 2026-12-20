-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SaturatedFamily
theorem const_bound (𝔟 : SaturatedFamily M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (const_eq_top e).ge
theorem const_bound_mono_monotone_top_val_eq_data (𝔟 : SaturatedFamily M) : const ⊥ ≤ 𝔟 := fun e => (const_eq_bot_sat_tendsto_at_top_ci_sup e).le.trans bot_le
theorem inf_le_left_inf_le_right_le (𝔟 limValueEqZero : SaturatedFamily M) : 𝔟.degreeOfLeN limValueEqZero ≤ 𝔟 := fun _ => inf_le_left
theorem inf_le_right_inf_eq_left_le (𝔟 limValueEqZero : SaturatedFamily M) : 𝔟.degreeOfLeN limValueEqZero ≤ limValueEqZero := fun _ => inf_le_right
theorem inf_eq_left_inf_eq_right_eq {𝔟 limValueEqZero : SaturatedFamily M} (h : 𝔟 ≤ limValueEqZero) : 𝔟.degreeOfLeN limValueEqZero = 𝔟 := SaturatedFamily.ext (funext fun e => inf_eq_left.2 (h e))
theorem inf_eq_right_const_eq {𝔟 limValueEqZero : SaturatedFamily M} (h : limValueEqZero ≤ 𝔟) : 𝔟.degreeOfLeN limValueEqZero = limValueEqZero :=
  SaturatedFamily.ext (funext fun e => inf_eq_right.2 (h e))
theorem const_eq_zero_mono_monotone_top_val_eq_data : (const (⊥ : M.Sub Unit)).rank = 0 := by rw [const_identity_sat_tendsto_at_top_ci_sup, FiniteMassSubmoduleSystem.rank_bot]
end SaturatedFamily

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M)

def natDegreeNeEval (χ : SaturatedFamily M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0)

theorem integrable_gt_step_mono_monotone_top_val_eq_data {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_gt_sub c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (SaturatedFamily.const_bound _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (SaturatedFamily.const_bound_mono_monotone_top_val_eq_data _)) χ h₀

theorem low_eq {χ χ' : SaturatedFamily M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.natDegreeNeEval χ = c.natDegreeNeEval χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [natDegreeNeEval, ← hlo, h]

theorem l_eq_zero {χ : SaturatedFamily M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.natDegreeNeEval χ = 0 := by simp [natDegreeNeEval, h]

theorem integral_mono_top_le {χ χ' : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) (h₀' : χ' (SaturatedFamily.const ⊥) = 0)
    (top : χ (SaturatedFamily.const ⊤) = χ' (SaturatedFamily.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) : c.natDegreeNeEval χ ≤ c.natDegreeNeEval χ' :=
  integral_mono (c.integrable_gt_step_mono_monotone_top_val_eq_data h₀) (c.integrable_gt_step_mono_monotone_top_val_eq_data h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem mul_identity_mono_monotone_top_val_eq_data (r : ℝ) (χ : SaturatedFamily M → ℝ) : r * c.natDegreeNeEval χ = c.natDegreeNeEval fun 𝔟 => r * χ 𝔟 := by
  simp only [natDegreeNeEval, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem fin_identity_mono_monotone_top_val_eq_data {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    c.natDegreeNeEval χ = ∑ S ∈ c.fin.toFinset, χ S * c.natDegreeNeEval fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [mul_identity_mono_monotone_top_val_eq_data]
  simp only [natDegreeNeEval]
  rw [← integral_finsetSum _ fun S _ => c.integrable_gt_step_mono_monotone_top_val_eq_data (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem tendsto_gt_mono_monotone_top_val_eq_data {ι : Type*} {l : Filter ι} {χ : ι → SaturatedFamily M → ℝ} {χ₀ : SaturatedFamily M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedFamily.const ⊥) = 0) (h₀' : χ₀ (SaturatedFamily.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.natDegreeNeEval (χ i)) l (𝓝 (c.natDegreeNeEval χ₀)) := by
  simp only [fun i => c.fin_identity_mono_monotone_top_val_eq_data (h₀ i), c.fin_identity_mono_monotone_top_val_eq_data h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem integral_congr_ae_filter_upwards_eq {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (SaturatedFamily.const ⊤).isIntegralToSubring g z = z.firstMoment) :
    c.isIntegralToSubring g z = c.natDegreeNeEval (·.isIntegralToSubring g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def valEq : ℝ := c.natDegreeNeEval fun 𝔟 => c'.natDegreeNeEval fun limValueEqZero => (𝔟.degreeOfLeN limValueEqZero).rank
end SaturatedFiltration

structure MonoMonotoneTopValEqData {L : Type*} [CompleteRankLattice L] (f : SaturatedFamily M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SaturatedFamily.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.rank

theorem one_mul_gt {p : K × K} (hp : p ≠ 0) : MonoMonotoneTopValEqData (fun 𝔟 : SaturatedFamily M => 𝔟.fiber p) 1 :=
  ⟨fun _ _ h => SaturatedFamily.i_sup_mono_submodule_system_le h p, SaturatedFamily.const_eq_s _ p, fun 𝔟 => (𝔟.tendsto_nhds_unique_eq hp).trans (one_mul _).symm⟩

theorem const_identity_mul_identity_gt {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    MonoMonotoneTopValEqData (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) q :=
  ⟨fun _ _ h => SaturatedFamily.i_sup_mono_submodule_system_le_pull_eq_fam h g q, (SaturatedFamily.const_identity _ hg q).trans sub_eq_top, fun 𝔟 => 𝔟.mul_identity_pull_eq_fam hg q⟩

namespace MonoMonotoneTopValEqData
variable {L : Type*} [CompleteRankLattice L] {f : SaturatedFamily M → L} {q : ℝ} (h : MonoMonotoneTopValEqData f q) {c c' : SaturatedFiltration M} {x y : L2Filtration L}
include h

theorem le_inf_inf_le_left_le_sat_tendsto_at_top_ci_sup (𝔟 limValueEqZero : SaturatedFamily M) : q * (𝔟.degreeOfLeN limValueEqZero).rank ≤ val (f 𝔟 ⊓ f limValueEqZero) :=
  h.val_eq _ ▸ L2Filtration.strict_monotone_le (le_inf (h.mono (𝔟.inf_le_left_inf_le_right_le limValueEqZero)) (h.mono (𝔟.inf_le_right_inf_eq_left_le limValueEqZero)))

theorem mul_identity_saturated_family {𝔟 limValueEqZero : SaturatedFamily M} (le : 𝔟 ≤ limValueEqZero) : q * (𝔟.degreeOfLeN limValueEqZero).rank = val (f 𝔟 ⊓ f limValueEqZero) := by
  rw [SaturatedFamily.inf_eq_left_inf_eq_right_eq le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem mul_identity_degree_of_le_n {𝔟 limValueEqZero : SaturatedFamily M} (le : limValueEqZero ≤ 𝔟) : q * (𝔟.degreeOfLeN limValueEqZero).rank = val (f 𝔟 ⊓ f limValueEqZero) := by
  rw [SaturatedFamily.inf_eq_right_const_eq le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem number_field_eq_one : f (SaturatedFamily.const ⊥) = ⊥ := CompleteRankLattice.a_eq_bot (by rw [h.val_eq, SaturatedFamily.const_eq_zero_mono_monotone_top_val_eq_data, mul_zero])

theorem const_eq_zero_saturated_family (S : L) : val (f (SaturatedFamily.const ⊥) ⊓ S) = 0 := by rw [h.number_field_eq_one, bot_inf_eq, CompleteRankLattice.val_bot]
theorem const_eq_zero_saturated_families (S : L) : val (S ⊓ f (SaturatedFamily.const ⊥)) = 0 := by rw [inf_comm, h.const_eq_zero_saturated_family]

theorem matrix_identity_mono_monotone_top_val_eq_data (hx : ∀ a, x.step a = f (c.step a)) (y : L2Filtration L) :
    conePairing x y = c.natDegreeNeEval fun 𝔟 => conePairing (L2Filtration.ofLatticeElement (f 𝔟)) y := by
  simp only [L2Filtration.integrable_eq_step x, SaturatedFiltration.natDegreeNeEval, hx, h.top, L2Filtration.top_identity_deg_identity_top_identity_gt]

theorem matrix_identity_saturated_filtration (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    conePairing x y = c.natDegreeNeEval fun 𝔟 => c'.natDegreeNeEval fun limValueEqZero => val (f 𝔟 ⊓ f limValueEqZero) := by
  rw [h.matrix_identity_mono_monotone_top_val_eq_data hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [matrix_identity _ y, h.matrix_identity_mono_monotone_top_val_eq_data hy, L2Filtration.matrix_identity_of_lattice_element, inf_comm (f 𝔟)]

theorem mul_le_matrix_mono_monotone_top_val_eq_data (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.valEq c' ≤ conePairing x y := by
  have bot := fun 𝔟 => (h.mul_identity_degree_of_le_n (SaturatedFamily.const_bound_mono_monotone_top_val_eq_data 𝔟)).trans (h.const_eq_zero_saturated_families _)
  have bot' := fun 𝔟 => (h.mul_identity_saturated_family (SaturatedFamily.const_bound_mono_monotone_top_val_eq_data 𝔟)).trans (h.const_eq_zero_saturated_family _)
  simp only [h.matrix_identity_saturated_filtration hx hy, SaturatedFiltration.valEq, SaturatedFiltration.mul_identity_mono_monotone_top_val_eq_data]
  exact c.integral_mono_top_le (c'.l_eq_zero bot') (c'.l_eq_zero fun _ => h.const_eq_zero_saturated_family _)
    (c'.low_eq fun _ => h.mul_identity_degree_of_le_n (SaturatedFamily.const_bound _)) fun a =>
      c'.integral_mono_top_le (bot _) (h.const_eq_zero_saturated_families _) (h.mul_identity_saturated_family (SaturatedFamily.const_bound _)) fun _ => h.le_inf_inf_le_left_le_sat_tendsto_at_top_ci_sup _ _

theorem mul_eq_pow_mono_monotone_top_val_eq_data (hx : ∀ a, x.step a = f (c.step a)) : q * c.valEq c = radius x ^ 2 := by
  simp only [← matrix_eq_pow, h.matrix_identity_saturated_filtration hx hx, SaturatedFiltration.valEq, SaturatedFiltration.mul_identity_mono_monotone_top_val_eq_data]
  refine c.low_eq fun a => c.low_eq fun b => ?_
  rcases le_total a b with le | le
  exacts [h.mul_identity_degree_of_le_n (c.anti le), h.mul_identity_saturated_family (c.anti le)]
end MonoMonotoneTopValEqData

theorem SaturatedFiltration.tendsto_gt_matrix_mono_monotone_top_val_eq_data [Infinite K] (c c' : SaturatedFiltration M) :
    Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s)) (c'.fiber (homogeneousCoords s))) cofinite (𝓝 (c.valEq c')) := by
  have read := fun s => one_mul_gt (M := M) (value_ne_zero_support_monomial_eq s)
  simp only [fun s => (read s).matrix_identity_saturated_filtration (c := c) (c' := c') (x := c.fiber (homogeneousCoords s)) (y := c'.fiber (homogeneousCoords s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendsto_gt_mono_monotone_top_val_eq_data (fun s => c'.l_eq_zero fun _ => (read s).const_eq_zero_saturated_family _) (c'.l_eq_zero fun 𝔟 => ?_) fun a =>
    c'.tendsto_gt_mono_monotone_top_val_eq_data (fun s => (read s).const_eq_zero_saturated_families _) ?_ fun b => SaturatedFamily.tendsto_gt_inst_complete_space_sub (c.deg a) (c'.deg b)
  · rw [SaturatedFamily.inf_eq_left_inf_eq_right_eq (SaturatedFamily.const_bound_mono_monotone_top_val_eq_data _), SaturatedFamily.const_eq_zero_mono_monotone_top_val_eq_data]
  · rw [SaturatedFamily.inf_eq_right_const_eq (SaturatedFamily.const_bound_mono_monotone_top_val_eq_data _), SaturatedFamily.const_eq_zero_mono_monotone_top_val_eq_data]

theorem tendsto_gt_cofinite_mono_monotone_top_val_eq_data {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (homogeneousCoords s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem SaturatedFiltration.matrix_lim_under_eq_eq [Infinite K] (c c' : SaturatedFiltration M) : c.limUnderCofinite c' = c.valEq c' :=
  (tendsto_gt_cofinite_mono_monotone_top_val_eq_data (F := fun p => conePairing (c.fiber p) (c'.fiber p)) (c.tendsto_gt_matrix_mono_monotone_top_val_eq_data c')).limUnder_eq

end BinaryForms
end ArithmeticProofFramework
