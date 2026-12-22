-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.Coord

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem
universe u


variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def toAffinePoint (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => coordImpl l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, coord_identity_coord] using hy _

omit [Fintype ι] in
theorem ack_membership_membership_comap_submodule {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    ackMembership K' x ∈ toAffinePoint K' A := fun l => by simp only [ackMembership, coord_identity_finite_mass_systems]; exact A.smul_mem (l 1) hx

structure SubmoduleSystemBasisSubmoduleRetData {M : SubmoduleSystem.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  xMemU : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, existsMatrix b π y ∈ X.1

namespace SubmoduleSystemBasisSubmoduleRetData
section PP
variable {M : SubmoduleSystem.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem valuation_iff_comap (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => y_mem_s b fun π => h'.xMemU _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := algebra_map_identity_finite_mass_systems F K'
  rw [← exists_matrix_eq_x b π hπ x]
  exact h'.ret_mem _ (l (h.xMemU x hx)) π

theorem hc_eq_prod_order_emb (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X) : S = S' :=
  le_antisymm ((h.valuation_iff_comap h').2 le_rfl) ((h'.valuation_iff_comap h).2 le_rfl)

theorem some_injective_hc_eq (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S X') : X = X' :=
  le_antisymm ((h.valuation_iff_comap h').1 le_rfl) ((h'.valuation_iff_comap h).1 le_rfl)

theorem number_field_eq_one (b : Module.Basis n K F) : SubmoduleSystemBasisSubmoduleRetData b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.sub_iff_s_identity.1 hx, value_eq_zero_coord]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, value_eq_zero_finite_mass_systems]; exact zero_mem _⟩

theorem degree_of_le_n (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : SubmoduleSystemBasisSubmoduleRetData b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.xMemU x hx.1, h'.xMemU x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem submodule_eq_top (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : SubmoduleSystemBasisSubmoduleRetData b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.add_iff_s_identity.1 hx
    rw [injective_matrix_coord]
    exact Submodule.add_mem_sup (h.xMemU a ha) (h'.xMemU a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [exists_matrix_identity_coord]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : SubmoduleSystemBasisSubmoduleRetData b S X) (t : Matrix κ ι F) :
    SubmoduleSystemBasisSubmoduleRetData b (S.map (arithmeticAction _ (t.map (algebraMap F K')))) (X.map (restrictScalarsMatrix b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.xMemU x hx, (inj_eq_arithmetic_action b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (exists_matrix_eq_arithmetic_action b π t y).symm⟩

theorem comap_submodule (h : SubmoduleSystemBasisSubmoduleRetData b T Y) (t : Matrix κ ι F) :
    SubmoduleSystemBasisSubmoduleRetData b (T.comap (arithmeticAction _ (t.map (algebraMap F K')))) (Y.comap (restrictScalarsMatrix b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← inj_eq_arithmetic_action]; exact h.xMemU _ hx,
    fun y hy π => by rw [Sub.submodule_system_iff_arithmetic_action, ← exists_matrix_eq_arithmetic_action]; exact h.ret_mem _ hy π⟩

theorem to_affine_point (b : Module.Basis n K F) (A : M.Sub ι) : SubmoduleSystemBasisSubmoduleRetData b (toAffinePoint K' A.1) (Sub.pi fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.submodule_system_iff.2 fun l => hy (natDegreeIdentity b π l)⟩
  rw [inj_eq_algebra_map]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ack_membership_membership_comap_submodule (Sub.submodule_system_iff.1 hx l))

theorem u_eq_submodule [DecidableEq ι] (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    S = (BasisTensorProductTheory.toAffinePoint K' X.1).map (arithmeticAction _ ((matrixCoord b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => y_mem_s b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, ack_membership_membership_comap_submodule (h.ret_mem y hy π), arithmetic_action_eq_inj b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => y_mem_s b fun π => ?_
    rw [inj_eq_algebra_map]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, arithmetic_action_eq_inj]
    exact h.xMemU _ (hy (natDegreeIdentity b π l))
end PP

theorem up {M : FiniteMassSubmoduleSystem.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : SubmoduleSystemBasisSubmoduleRetData b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), SubmoduleSystemBasisSubmoduleRetData c S Y ∧ Fintype.card n * FiniteMassSubmoduleSystem.rank Y = Fintype.card m * FiniteMassSubmoduleSystem.rank X := by
  classical
  have hX : (Sub.pi fun _ : n => X).map (restrictScalarsMatrix b (matrixCoord b ι)) = X :=
    ((to_affine_point b X).map (matrixCoord b ι)).some_injective_hc_eq (by rwa [← h.u_eq_submodule])
  have e : ((matrixCoord b ι).map φ).map (algebraMap E K') = (matrixCoord b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (to_affine_point (K' := K') c X).map ((matrixCoord b ι).map φ)
  rw [e, ← h.u_eq_submodule] at hY
  exact ⟨_, hY, by rw [card_in_proof_matrix φ b c, hX]⟩
end SubmoduleSystemBasisSubmoduleRetData

section Bc
variable {M : SubmoduleSystem.{u} K}

theorem submodule_forall_and_eq (A B : M.Sub ι) : toAffinePoint K' (A ⊓ B).1 = toAffinePoint K' A.1 ⊓ toAffinePoint K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem sub_eq_top_comap_submodule : toAffinePoint K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem sub_eq_bot_comap_submodule : toAffinePoint K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := SubmoduleSystemBasisSubmoduleRetData.to_affine_point (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.sub_eq_bot_order_on_submodules] at h
  exact h.hc_eq_prod_order_emb (.number_field_eq_one _)

theorem sub_eq_comap_submodule (A B : M.Sub ι) : toAffinePoint K' (A ⊔ B).1 = toAffinePoint K' A.1 ⊔ toAffinePoint K' B.1 := by
  have h := SubmoduleSystemBasisSubmoduleRetData.to_affine_point (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.sub_identity_order_on_submodules] at h
  exact h.hc_eq_prod_order_emb ((SubmoduleSystemBasisSubmoduleRetData.to_affine_point _ A).submodule_eq_top (.to_affine_point _ B))

theorem arithmetic_action_identity_comap_submodule (t : Matrix κ ι K) (A : M.Sub ι) :
    toAffinePoint K' (A.map t).1 = (toAffinePoint K' A.1).map (arithmeticAction _ (t.map (algebraMap K K'))) := by
  have h := (SubmoduleSystemBasisSubmoduleRetData.to_affine_point (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [matrix_identity_filtration_heights, sub_identity_matrix] at h
  exact (SubmoduleSystemBasisSubmoduleRetData.to_affine_point _ _).hc_eq_prod_order_emb h

theorem comap_submodule_eq_comap_comap_submodule (t : Matrix κ ι K) (B : M.Sub κ) :
    toAffinePoint K' (B.comap t).1 = (toAffinePoint K' B.1).comap (arithmeticAction _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [arithmetic_action_eq_sum]
end Bc

end ArithmeticProofFramework.BasisTensorProductTheory
