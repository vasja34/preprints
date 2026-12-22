module

public import UnaryHeights.Observations.Layer

@[expose] public section

/-! Work in the actual measured subquotient of the unit by its depth n
multiple. Keep each named cut, the prime and the level fixed. -/

noncomputable section
namespace HeightTest.Level
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions
open ToOrderEmbeddingOfMapLEIffTheory

set_option maxHeartbeats 900000
variable {i j : Type} [Fintype i] [Fintype j]

abbrev Formula (i : Type) [Fintype i] := SubmoduleEval ℤ Label i

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ)
abbrev inclusion := (place A p).scale_le _ (Nat.cast_nonneg n) _ submodule_system_sub_mem
abbrev Q := Cut.part (place A p).toMeasuredSubmoduleSystem (place A p).o ((place A p).scale n (place A p).o) (inclusion A p n)

def named (a : Label) : (Q A p n).Sub Unit :=
  Cut.cut (inclusion A p n) (A.realize p (RankComparison.cuts A a))

abbrev read (e : Formula i) := SubmoduleEval.eval (M := (Q A p n).toSubmoduleSystem)
  (named A p n) e

def weight (e : Formula i) : ℝ := ((Q A p n).rel (read A p n e) ⊥).toReal

def lift (X : (Q A p n).Sub i) : (place A p).Sub i :=
  Cut.lift (inclusion A p n) X

theorem floor (i : Type) [Fintype i] : lift A p n (⊥ : (Q A p n).Sub i) =
    (place A p).scale n ((place A p).o.pow i) := by
  rw [lift, Cut.bot, univ_identity_sup_identity_eq _ submodule_system_sub_mem]

theorem below (X : (Q A p n).Sub i) : lift A p n X ≤ (place A p).o.pow i := by
  have t := Cut.meet (inclusion A p n) X ⊤
  rw [inf_top_eq, Cut.top] at t
  exact inf_eq_left.mp t.symm

theorem above (X : (Q A p n).Sub i) :
    (place A p).scale n ((place A p).o.pow i) ≤ lift A p n X := by
  rw [← floor]
  have t := Cut.join (inclusion A p n) X ⊥
  rw [sup_bot_eq] at t
  exact sup_eq_left.mp t.symm

theorem top_lift (i : Type) [Fintype i] :
    lift A p n (⊤ : (Q A p n).Sub i) = (place A p).o.pow i :=
  Cut.top _

theorem named_lift (a : Label) : lift A p n (named A p n a) =
    (Word.seed n (.gen a)).run A p := by
  rw [lift, named, Cut.round, inf_eq_left.mpr (A.isPure_and_localRank_eq_rank p _).1.2.1,
    ← univ_identity_sup_identity_eq _ submodule_system_sub_mem]
  rfl

theorem sum_lift (t : Matrix j i ℤ) (X : (Q A p n).Sub i) (Y : (Q A p n).Sub j) :
    lift A p n (X.map t ⊔ Y) = (lift A p n X).map t ⊔ lift A p n Y := by
  have m := above A p n Y
  unfold lift at *
  rw [Cut.join, Cut.image, ← univ_identity_sup_identity_eq _ submodule_system_sub_mem,
    sup_assoc, sup_eq_right.mpr m]

theorem meet_lift (t : Matrix j i ℤ) (X : (Q A p n).Sub i) (Y : (Q A p n).Sub j) :
    lift A p n (X ⊓ Y.comap t) = lift A p n X ⊓ (lift A p n Y).comap t := by
  have m := below A p n X
  unfold lift at *
  rw [Cut.meet, Cut.inverse, inf_comm _ ((place A p).o.pow i), ← inf_assoc, inf_eq_left.mpr m]

def Represents (n : ℕ) (e : Formula i) (x : Word i) : Prop :=
  ∀ A p, lift A p n (read A p n e) = x.run A p

theorem weight_height {e : Formula i} {x : Word i} (h : Represents n e x) :
    weight A p n e = x.height A p + n * Fintype.card i := by
  have f := floor A p n i
  have b := above A p n (read A p n e)
  rw [h A p] at b
  let T := place A p
  have z : T.toLatticeSystem.logIndex (T.o.pow i) = 0 := sub_self _
  unfold weight Q
  rw [Cut.rel]
  change ((place A p).rel (lift A p n (read A p n e)) (lift A p n ⊥)).toReal = _
  rw [h A p, f, rel_identity_unit_translation (x.lat A p)
      (h_s_tendsto_mem n ((place A p).pow_mem i)), sup_eq_left.mpr b,
    integral_identity_identity_range_gt_rel _ ((place A p).pow_mem i), z, zero_sub, sub_neg_eq_add]
  rfl

end HeightTest.Level
