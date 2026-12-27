-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.OfApply
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.UnivTopIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R}
open RadialMetricAction

private theorem bdd_below_ge_dist (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem c_bound_step_strict_bound {L : Type*} [CompleteRankLattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem matrix_identity_step_strict_bound (x : M.F) : conePairing (C.step_condition_steps_closed x) (C.step_condition_steps_closed V) = conePairing x V :=
  C.matrix_identity_univ_top_identity x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem dist_ge_step_strict_bound {x : M.F} {A : ℝ≥0} (hx : L2Filtration.LowStepFtopData x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.step_condition_steps_closed x) (C.step_condition_steps_closed y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (L2Filtration.dist_ge_of_apply (Finset.univ.image g) (2 * A) V x y).trans ?_
  have hZImpl := fun j a => c_bound_step_strict_bound (hg j)
    (L2Filtration.step_bound_in_proof_of_apply (L2Filtration.of_apply_step_rank_integrals (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => c_bound_step_strict_bound (hg j)
    (L2Filtration.step_le_of_apply _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize L2Filtration.comp _ (L2Filtration.of_apply_step_rank_integrals (Finset.univ.image g) (2 * A)) V = Z at hZImpl hX ⊢
  have iso : dist (C.step_condition_steps_closed (y ⊞₂ Z)) (C.step_condition_steps_closed (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    L2Filtration.dist_identity_shift_is_compl _ _ _ (C.matrix_identity_univ_top_identity _ hX)
  have box : ∀ z, C.step_condition_steps_closed (z ⊞₂ Z) = C.step_condition_steps_closed z ⊞₂ C.step_condition_steps_closed Z := fun z =>
    C.valueNonnegPolynomialLe.continuous_continuous_eq (C.matrix_identity_univ_top_identity z hZImpl)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using dist_bound _ (C.step_condition_steps_closed Z) _ (C.step_condition_steps_closed Z)

theorem dist_ge (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.step_condition_steps_closed x) (C.step_condition_steps_closed y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.step_condition_steps_closed x) (C.step_condition_steps_closed y) + 2 * dist x (x.truncate n)) atTop
      (𝓝 (dist (C.step_condition_steps_closed x) (C.step_condition_steps_closed y))) := by
    simpa using ((L2Filtration.tendsto_gt_dist_low_step_ftop_data x).const_mul 2).const_add (dist (C.step_condition_steps_closed x) (C.step_condition_steps_closed y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := dist_ge_step_strict_bound C hC (L2Filtration.low_ite_eq_left x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.truncate n) ≤
      ⨅ t : ℝ≥0, dist (x.truncate n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := dist_bound x (t • V) (x.truncate n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (bdd_below_ge_dist V x y) t, dist_triangle (x ⊞₂ t • V) (x.truncate n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.step_condition_steps_closed x) (C.step_condition_steps_closed (x.truncate n)) ≤ dist x (x.truncate n) := by
    simpa [SubAntiAntitoneCastSuccLeSuccData.app_gt] using C.valueNonnegPolynomialLe.lipschitz_with_in_proof_lipschitz_with.dist_le_mul x (x.truncate n)
  linarith [dist_triangle_left (C.step_condition_steps_closed (x.truncate n)) (C.step_condition_steps_closed y) (C.step_condition_steps_closed x)]
end SubAntiAntitoneCastSuccLeSuccData

theorem step_identity_step_strict_bound {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.step_condition_steps_closed W = C.univTopIdentity v := by
  obtain ⟨n, β, mono, top, eq⟩ := L2Filtration.strict_mono_eq_step hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    SubAntiAntitoneCastSuccLeSuccData.step_condition_identity_univ_top_identity _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem step_strict_bound (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.step_condition_steps_closed V) (C.univTopIdentity v) < ε := by
  obtain ⟨W, fin, steps, is_open_mem_target⟩ := V.range_strict_bound_norm_le_pow hε
  obtain ⟨C, v, hC, e⟩ := step_identity_step_strict_bound fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [SubAntiAntitoneCastSuccLeSuccData.app_gt] using C.valueNonnegPolynomialLe.lipschitz_with_in_proof_lipschitz_with.dist_le_mul V W) is_open_mem_target
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
