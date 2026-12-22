module

public import UnaryHeights.Extensions.Carrier
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Inside
open scoped nonZeroDivisors
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {p : Nat.Primes} (ht : T.SubmoduleSystemSubCondition p.val)
include ht

theorem units (n : ℤ) (hn : n ≠ 0) : Function.Bijective (fun x : U T => n • x) := by
  cases n with
  | ofNat n =>
    change Function.Bijective (fun x : U T => (n : ℤ) • x)
    simp only [natCast_zsmul]
    exact division ht n (by rintro rfl; exact hn rfl)
  | negSucc n =>
    have e : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by simp [Int.negSucc_eq]
    rw [e]
    simp only [neg_zsmul,natCast_zsmul]
    have inv : Function.Bijective (fun x : U T => -x) :=
      ⟨fun _ _ h => neg_injective h,fun x => ⟨-x,neg_neg x⟩⟩
    exact inv.comp (division ht (n+1) (Nat.succ_ne_zero _))

theorem localized : IsLocalizedModule ℤ⁰ (LinearMap.id : U T →ₗ[ℤ] U T) where
  map_units s := by
    apply (Module.End.isUnit_iff _).mpr
    exact units ht s.val (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
  surj y := ⟨(y,1),one_smul _ _⟩
  exists_of_eq e := ⟨1,congrArg (fun a : U T => (1 : ℤ⁰) • a) e⟩

@[instance_reducible] def rational (h : T.SubmoduleSystemSubCondition p.val) : Module ℚ (U T) :=
  have := localized h
  IsLocalizedModule.module ℤ⁰ (LinearMap.id : U T →ₗ[ℤ] U T)

theorem unique : ∃! _m : Module ℚ (U T), True :=
  ⟨rational ht,trivial,fun _ _ => Subsingleton.elim _ _⟩

omit ht in
theorem inhabited (A : ArithmeticGaussianGeometry) (l : Nat.Primes) : Nontrivial (U (place A l)) := by
  let V := place A l
  by_contra! h
  have b : V.o ≤ ⊥ := by
    intro x hx
    let y : U V := ⟨x (),V.o,ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem,hx⟩
    have z : y = 0 := Subsingleton.elim _ _
    change x = 0
    exact funext fun _ => congrArg Subtype.val z
  exact one_ne_zero ((mass A l).symm.trans (V.rel_eq_zero_of_le (b.trans bot_le)))

end Inside
end LocalExtensions
