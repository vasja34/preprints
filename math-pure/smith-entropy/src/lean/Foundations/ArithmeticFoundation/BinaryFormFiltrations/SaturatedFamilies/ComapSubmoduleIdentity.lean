-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

namespace ArithmeticProofFramework.BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem arithmetic_action_submodule_le (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (piSubspace U).map T ≤ piSubspace U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iff_equiv_identity U _).2 fun i => ?_
  have e : (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [arithmeticAction]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((iff_equiv_identity U x).1 hx j))

theorem comap_submodule_identity_saturated_families (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (piSubspace U).comap T = piSubspace U := by
  refine le_antisymm (fun x hx => (iff_equiv_identity U x).2 fun i => ?_) fun x hx => arithmetic_action_submodule_le hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => arithmeticAction M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [arithmeticAction, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((iff_equiv_identity U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end ArithmeticProofFramework.BinaryForms
