module

public import UnaryHeights.Observations.Tower

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]
namespace Depth
open LocalExtensions

variable {s t : Profile}

theorem readback (h : ∀ (p : Nat.Primes) (k : ℕ),
    (audit (model s) p ((p.val ^ k : ℕ) : ℤ)).1 =
    (audit (model t) p ((p.val ^ k : ℕ) : ℤ)).1) : s = t := by
  funext p
  have z := h p (max (s p) (t p))
  rw [powers,powers,min_eq_right (le_max_left _ _),min_eq_right (le_max_right _ _)] at z
  exact Nat.cast_injective (R:=ℝ≥0∞) z

theorem forbidden (ne : s ≠ t) : ¬ ∃ u, Embeds (model s) (model t) u := by
  rintro ⟨_,h⟩
  exact ne (readback fun p _ => congrArg Prod.fst (invariant h p _).symm)

theorem classified : (∃! u, Embeds (model s) (model t) u) ↔ s = t := by
  constructor
  · intro h
    exact by_contra fun ne => forbidden ne h.exists
  · rintro rfl
    exact (MinimalSystems.local_to_global (certified s) (certified s).1.2.1).mp
      fun l => ⟨_,MinimalSystems.identity _ l,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩

def above (b s : Profile) : Profile := fun p => b p + 1 + s p

theorem injective (b : Profile) : Function.Injective (above b) :=
  fun _ _ h => funext fun p => Nat.add_left_cancel (congrFun h p)

theorem bounded (b s t : Profile) (p : Nat.Primes) {n : ℤ} (h : n ≠ 0)
    (v : padicValInt p.val n ≤ b p + 1) :
    audit (model (above b s)) p n = audit (model (above b t)) p n := by
  have a (w : Profile) : padicValInt p.val n ≤ above b w p := v.trans (Nat.le_add_right _ _)
  rw [formula _ _ h,formula _ _ h,min_eq_left (a s),min_eq_left (a t)]

theorem primes (b s t : Profile) (p q : Nat.Primes) :
    audit (model (above b s)) p q.val = audit (model (above b t)) p q.val := by
  apply bounded b s t p (Int.natCast_ne_zero.mpr q.property.ne_zero)
  by_cases g : p = q
  · subst q
    rw [padicValInt.self p.property.one_lt]
    omega
  · have nd : ¬ p.val ∣ q.val :=
      fun h => g (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp h))
    rw [padicValInt.of_nat,multiplicity_eq_zero_of_not_dvd nd]
    exact Nat.zero_le _

theorem finite_tests (F : Nat.Primes → Finset ℤ) :
    ∃ b : Profile, ∀ s t : Profile, ∀ p, ∀ n ∈ F p, n ≠ 0 →
      audit (model (above b s)) p n = audit (model (above b t)) p n := by
  let b : Profile := fun p => (F p).sup (padicValInt p.val)
  refine ⟨b,fun s t p n m h => bounded b s t p h ?_⟩
  exact (Finset.le_sup m).trans (Nat.le_succ (b p))
end Depth

end HeightTest
