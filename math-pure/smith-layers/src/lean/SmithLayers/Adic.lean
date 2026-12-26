module

public import SmithLayers.Length

@[expose] public section

noncomputable section
namespace SmithLayers.Local

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

def thickening (I : Ideal R) (Y : Submodule R M) (n : ℕ) :=
  Y ⊔ I^n • (⊤ : Submodule R M)

theorem separated [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (I : Ideal R) (u : I ≠ ⊤) (Y : Submodule R M) :
    ⨅ n, thickening I Y n = Y := by
  refine le_antisymm ?_ (le_iInf fun _ => le_sup_left)
  intro x e
  apply (Submodule.Quotient.mk_eq_zero Y).mp
  change Y.mkQ x ∈ (⊥ : Submodule R (M ⧸ Y))
  rw [← I.iInf_pow_smul_eq_bot_of_isLocalRing u,Submodule.mem_iInf]
  intro n
  have z : (thickening I Y n).map Y.mkQ = I^n • ⊤ := by
    have b : Y.map Y.mkQ = ⊥ := by
      rw [← le_bot_iff,Submodule.map_le_iff_le_comap,← LinearMap.ker,Submodule.ker_mkQ]
    rw [thickening,Submodule.map_sup,b,bot_sup_eq,Submodule.map_smul'',Submodule.map_top,
      Submodule.range_mkQ]
  rw [← z]
  exact ⟨x,(Submodule.mem_iInf _).mp e n,rfl⟩

/-- No finite-length condition on the original quotient is needed. -/
theorem descending (A : ℕ → Submodule R M) (d : Antitone A) (X : Submodule R M) :
    rel X (⨅ n, A n) = ⨆ n, rel X (A n) := by
  refine le_antisymm ?_ (iSup_le fun n => anti _ (iInf_le A n))
  by_cases b : (⨆ n, rel X (A n)) = ⊤
  · rw [b]; exact le_top
  obtain ⟨k,e⟩ := ENat.exists_eq_iSup_of_lt_top (lt_top_iff_ne_top.mpr b)
  have f : rel X (A k) ≠ ⊤ := e.symm ▸ b
  have a : X ⊓ A k ≤ ⨅ n, A n := by
    apply le_iInf
    intro n
    by_cases h : n ≤ k
    · exact inf_le_right.trans (d h)
    apply strict
    apply le_antisymm _ (show (0:ℕ∞) ≤ _ from bot_le)
    apply (ENat.add_le_add_iff_left f).mp
    rw [add_zero,← split X (d (le_of_not_ge h)),e]
    exact le_iSup (fun i => rel X (A i)) n
  rw [split X (iInf_le A k),self_zero a,add_zero,e]

theorem continuous [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (I : Ideal R) (u : I ≠ ⊤) (X Y : Submodule R M) :
    rel X Y = ⨆ n, rel X (thickening I Y n) := by
  have a : Antitone (thickening I Y) :=
    fun _ _ h => sup_le_sup_left (Submodule.smul_mono_left (Ideal.pow_le_pow_right h)) _
  exact (congrArg (rel X) (separated I u Y).symm).trans (descending _ a X)

end SmithLayers.Local
