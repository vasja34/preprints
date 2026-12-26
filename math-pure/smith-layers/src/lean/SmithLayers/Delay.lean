module

public import SmithLayers.Stopping

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open IsLocalRing
open scoped Pointwise

variable {R M : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {π : R} (u : Irreducible π)
  {I J : Type} [Fintype I] [Fintype J]


include u

omit [IsDiscreteValuationRing R] in
theorem undo [Module.IsTorsionFree R M] (X : Submodule R M) :
    lift π (π • X) = X := by
  rw [lift, Submodule.pointwise_smul_def,
    Submodule.comap_map_eq_of_injective (smul_right_injective _ u.ne_zero)]

omit [IsDiscreteValuationRing R] in
theorem remaining [Module.IsTorsionFree R M] (n s : ℕ) :
    (lift π)^[n] (level π s : Submodule R M) = level π (s-n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih, ← Nat.sub_sub]
    cases s - n with
    | zero => rw [Nat.zero_sub,start,lift,Submodule.comap_top]
    | succ t => rw [next_level t,undo u, Nat.succ_sub_one]

theorem visible (s i : ℕ) :
    (meter u I).readAt (level π s) i = if s ≤ i then Fintype.card I else 0 := by
  change Module.finrank (ResidueField R) (red ((lift π)^[i] (level π s : Submodule R (I → R)))) = _
  rw [remaining u]
  apply Nat.cast_injective (R:=ℕ∞)
  rw [← layer u]
  split
  next h => rw [Nat.sub_eq_zero_of_le h,start,unary_step u]
  next h => rw [self_zero (tower u (by omega)),Nat.cast_zero]

theorem late (s i : ℕ) :
    (meter u I).gap (level π s) (level π (s+1)) i =
      if i = s then Fintype.card I else 0 := by
  rw [Meter.gap,sup_eq_left.mpr (tower u (Nat.le_succ _)),visible,visible]
  split_ifs <;> omega

theorem reversed (s t i : ℕ) (h : t ≤ s) :
    (meter u I).gap (level π s) (level π t) i = 0 := by
  rw [Meter.gap,sup_eq_right.mpr (tower u h),Nat.sub_self]

theorem forever (s i : ℕ) :
    (meter u I).gap (level π s) ⊥ i = if s ≤ i then Fintype.card I else 0 := by
  have a : lift π (⊥ : Submodule R (I → R)) = ⊥ := by
    simpa only [Submodule.pointwise_smul_def,Submodule.map_bot] using undo u (⊥ : Submodule R (I → R))
  have b : (meter u I).readAt ⊥ i = 0 := by
    change Module.finrank (ResidueField R) (red ((lift π)^[i] (⊥ : Submodule R (I → R)))) = _
    apply Nat.cast_injective (R:=ℕ∞)
    rw [← layer u,Function.iterate_fixed a,self_zero bot_le,Nat.cast_zero]
  rw [Meter.gap,sup_bot_eq,visible,b,Nat.sub_zero]

end SmithLayers.Local
