-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.MatrixActionAndDirectSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CompLeftFromRowsTheory
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def aevalEqZeroIccSub (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem valuation_le_one_icc_sub (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    aevalEqZeroIccSub j q S ≤ aevalEqZeroIccSub j q T ↔ S ≤ T := by
  rw [aevalEqZeroIccSub, aevalEqZeroIccSub, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem above_identity_icc_sub (hj : Function.Injective j) (S T : Submodule R Q) :
    aevalEqZeroIccSub j q (S ⊓ T) = aevalEqZeroIccSub j q S ⊓ aevalEqZeroIccSub j q T := by
  rw [aevalEqZeroIccSub, Submodule.comap_inf, Submodule.map_inf _ hj, aevalEqZeroIccSub, aevalEqZeroIccSub]

theorem bot_identity_to_fun_map_add (Z : Submodule R X) : aevalEqZeroIccSub j q (Z.map q) = Z.map j ⊔ aevalEqZeroIccSub j q ⊥ := by
  rw [aevalEqZeroIccSub, Submodule.comap_map_eq, Submodule.map_sup, aevalEqZeroIccSub, Submodule.comap_bot]

theorem above_identity (hq : Function.Surjective q) (S T : Submodule R Q) :
    aevalEqZeroIccSub j q (S ⊔ T) = aevalEqZeroIccSub j q S ⊔ aevalEqZeroIccSub j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, bot_identity_to_fun_map_add, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem comap_eq_bot (Z : Submodule R Y) : aevalEqZeroIccSub j q ((Z.comap j).map q) = Z ⊓ aevalEqZeroIccSub j q ⊤ ⊔ aevalEqZeroIccSub j q ⊥ := by
  rw [bot_identity_to_fun_map_add, Submodule.map_comap_eq, inf_comm, aevalEqZeroIccSub, aevalEqZeroIccSub, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem sub_identity_icc_sub (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : aevalEqZeroIccSub j' q' (S.map a) = (aevalEqZeroIccSub j q S).map c ⊔ aevalEqZeroIccSub j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, bot_identity_to_fun_map_add, ← Submodule.map_comp, ← hcb, Submodule.map_comp, aevalEqZeroIccSub, aevalEqZeroIccSub]

theorem comap_identity_to_fun_map_add (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : aevalEqZeroIccSub j q (S.comap a) = (aevalEqZeroIccSub j' q' S).comap c ⊓ aevalEqZeroIccSub j q ⊤ := by
  have preimage : (S.comap a).comap q = ((aevalEqZeroIccSub j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, aevalEqZeroIccSub,
      Submodule.comap_map_eq_of_injective hj']
  rw [aevalEqZeroIccSub, preimage, Submodule.map_comap_eq, inf_comm, aevalEqZeroIccSub, aevalEqZeroIccSub, Submodule.comap_top, Submodule.map_top]
end Over

section TruncCarrier
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def toFunMapAddMeasuredSystems (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_in_proof_to_fun_map_add (A : Submodule R (κ → W)) : Function.Injective (toFunMapAddMeasuredSystems A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem surjective_comp_left {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem arithmetic_action_eq_comp_left [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : arithmeticAction Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ arithmeticAction X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmetic_action_eq_sum]

open Classical in
theorem arithmetic_action_identity_comp_left_from_rows_theory [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    arithmeticAction W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ toFunMapAddMeasuredSystems A ι = toFunMapAddMeasuredSystems A ι' ∘ₗ arithmeticAction A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [arithmetic_action_eq_sum, toFunMapAddMeasuredSystems, Fintype.sum_prod_type, Matrix.one_apply]

theorem arithmetic_action_identity_to_fun_map_add [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => arithmeticAction (∀ i, V i) t x k i) = arithmeticAction (V i) t fun k => x k i := by
  funext k
  simp [arithmetic_action_eq_sum]
end TruncCarrier

end ArithmeticProofFramework.CompLeftFromRowsTheory
