module

public import SmithLayers.Uniform
public import SmithLayers.Program

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open IsLocalRing
open scoped Pointwise

variable {R M : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {π : R} (u : Irreducible π)
  {I J : Type} [Fintype I] [Fintype J]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem diamond (X Y H : Submodule R M) (e : H ≤ Y) :
    rel (X ⊔ Y) (X ⊔ H) = rel Y ((X ⊓ Y) ⊔ H) := by
  have eq : X ⊔ Y = Y ⊔ (X ⊔ H) := by
    rw [← sup_assoc,sup_eq_left.mpr (e.trans le_sup_left),sup_comm]
  rw [eq,join,← meet Y (X ⊔ H),← inf_sup_assoc_of_le X e,inf_comm]

def meter (u : Irreducible π) (I : Type) [Fintype I] : Meter (Submodule R (I → R)) where
  floorAt := level π
  start := start
  down := tower u
  shrink X := π • X
  lift := lift π
  mono := lift_mono
  part := divide
  size X Y := (rel X Y).toNat
  refl n := by rw [self_zero le_rfl]; rfl
  chain e a b := by
    rw [chain a b,ENat.toNat_add (bounded u _ (e.trans a)) (bounded u _ e)]
  modular X Y n e := by rw [diamond X Y _ e]
  shift X n := by rw [join,join,next_level n,cancel u]
  rank X := Module.finrank (ResidueField R) (red X)
  reads X := by rw [join,layer u,ENat.toNat_natCast]
  ordered := by
    intro X Y e
    have a := mono e (level π 1)
    rw [layer u,layer u] at a
    exact_mod_cast a

include u

theorem finite_record (X Y : Submodule R (I → R)) (n : ℕ) :
    rel X (Y ⊔ level π n) = ↑((meter u I).thick X Y n) := by
  change _ = ((rel ((X ⊔ Y) ⊔ level π n) (Y ⊔ level π n)).toNat : ℕ∞)
  rw [thicken,ENat.natCast_toNat (bounded u _ le_sup_right)]

theorem exact_limit (X Y : Submodule R (I → R)) :
    rel X Y = ⨆ n, ↑((meter u I).thick X Y n) := by
  rw [limit u]
  exact iSup_congr (finite_record u X Y)

theorem complete (X Y : Submodule R (I → R)) :
    rel X Y = ⨆ n, ↑(∑ i ∈ Finset.range n, (meter u I).gap X Y i) :=
  (meter u I).directed rel (exact_limit u) X Y

end SmithLayers.Local
