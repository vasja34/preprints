module

public import SmithLayers.Residue

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open IsLocalRing
open scoped Pointwise

variable {R M : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {π : R} (u : Irreducible π)
  {I J : Type} [Fintype I] [Fintype J]

section
omit [IsDomain R] [IsDiscreteValuationRing R]

theorem embedding {N : Type} [AddCommGroup N] [Module R N] (X Y : Submodule R M)
    (f : M →ₗ[R] N) (i : Function.Injective f) :
    rel (X.map f) (Y.map f) = rel X Y := by
  rw [image,Submodule.comap_map_eq_of_injective i]

theorem start : (level π 0 : Submodule R M) = ⊤ := by simp [level]

theorem next_level (n : ℕ) :
    (level π (n+1) : Submodule R M) = π • level π n := by rw [level,pow_succ',mul_smul]; rfl

def lift (π : R) (X : Submodule R M) := X.comap (DistribSMul.toLinearMap R M π)

theorem lift_mono : Monotone (lift (M:=M) π) := fun _ _ e => Submodule.comap_mono e

theorem divide (X : Submodule R M) :
    π • lift π X = X ⊓ level π 1 := by
  rw [Submodule.pointwise_smul_def,lift,Submodule.map_comap_eq,inf_comm,
    level,pow_one,Submodule.pointwise_smul_def,Submodule.map_top]

end

include u

theorem tower : Antitone (level (M:=M) π) := by
  intro i j e
  rw [levels u,levels u]
  exact Submodule.smul_mono_left (Ideal.pow_le_pow_right e)

omit [IsDiscreteValuationRing R] in
theorem cancel [Module.IsTorsionFree R M] (X Y : Submodule R M) :
    rel (π • X) (π • Y) = rel X Y := by
  rw [Submodule.pointwise_smul_def,Submodule.pointwise_smul_def]
  exact embedding _ _ _ (smul_right_injective M u.ne_zero)

theorem step [Module.IsTorsionFree R M] (X : Submodule R M) (n : ℕ) :
    rel X (level π (n+1)) = rel X (level π 1) + rel (lift π X) (level π n) := by
  rw [split X (tower u (Nat.succ_pos n)),← divide,next_level n,cancel u]

theorem margin (n : ℕ) :
    rel (⊤ : Submodule R (I → R)) (level π n) = ↑(n * Fintype.card I) := by
  induction n with
  | zero => rw [start,self_zero le_rfl,zero_mul,Nat.cast_zero]
  | succ n ih =>
    rw [step u,unary_step u,lift,Submodule.comap_top,ih,Nat.succ_mul,Nat.cast_add,add_comm]

theorem scaled [Module.Free R M] [Module.Finite R M] (n : ℕ) :
    rel (⊤ : Submodule R M) (level π n) = ↑(n * Module.finrank R M) := by
  let e := (Module.finBasis R M).equivFun
  rw [← embedding _ _ e.toLinearMap e.injective,level,Submodule.map_pointwise_smul,
    Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective,← level,margin u,Fintype.card_fin]

theorem intrinsic (X : Submodule R (I → R)) (n : ℕ) :
    rel X (π^n • X) = ↑(n * Module.finrank R X) := by
  have e := scaled (M := ↥X) u n
  rw [← embedding _ _ X.subtype X.subtype_injective,level,Submodule.map_pointwise_smul,
    Submodule.map_subtype_top] at e
  exact e

theorem bounded (X : Submodule R (I → R)) {Y : Submodule R (I → R)}
    {n : ℕ} (e : level π n ≤ Y) : rel X Y ≠ ⊤ := by
  have b := (anti X e).trans (mono le_top _)
  rw [margin u] at b
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top : (↑(n * Fintype.card I) : ℕ∞) ≠ ⊤) b

theorem limit [Module.Finite R M] (X Y : Submodule R M) :
    rel X Y = ⨆ n, rel X (Y ⊔ level π n) := by
  rw [continuous (maximalIdeal R) Ideal.IsPrime.ne_top']
  exact iSup_congr fun n => by rw [levels u]; rfl

end SmithLayers.Local
