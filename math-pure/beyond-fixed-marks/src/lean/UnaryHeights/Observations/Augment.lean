module

public import UnaryHeights.Observations.Layer

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]
namespace Depth
open LocalExtensions

def record (M : MeasuredSubmoduleSystem.{0} ℤ) (n : ℤ) := (nullity M n,loss M n)

theorem keep {M N : MeasuredSubmoduleSystem.{0} ℤ} (f : Hom M.toSubmoduleSystem N.toSubmoduleSystem)
    (h : ∀ i [Fintype i] X Y, N.rel (f.app i X) (f.app i Y) = M.rel X Y) (n : ℤ) :
    record N n = record M n := by
  unfold record loss nullity
  apply Prod.ext
  · simpa only [Hom.app_comap,map_bot] using h Unit ((⊥ : M.Sub Unit).comap (mul n)) ⊥
  · simpa only [Hom.app_map,map_top] using h Unit ⊤ ((⊤ : M.Sub Unit).map (mul n))

theorem add (M K : MeasuredSubmoduleSystem.{0} ℤ) (n : ℤ) :
    record (Side.sum M K 1) n = record M n + record K n := by
  change (Side.δ M K 1 ((⊥ : (Side.P M K).Sub Unit).comap (mul n)) ⊥,
    Side.δ M K 1 (⊤ : (Side.P M K).Sub Unit) ((⊤ : (Side.P M K).Sub Unit).map (mul n))) = _
  simp only [Side.δ,Hom.app_comap,Hom.app_map,map_bot,map_top,ENNReal.coe_one,one_mul]
  rfl

theorem augment (T : ClosedSubmoduleSystem) (K : MeasuredSubmoduleSystem.{0} ℤ) :
    ∃ N : CompleteMeasuredSubmoduleSystem.{0} ℤ, Nonempty (LocalExtensions.Frame T N) ∧
      ∀ n, record N.toMeasuredSubmoduleSystem n = record T.toMeasuredSubmoduleSystem n + record K n := by
  let M := T.toMeasuredSubmoduleSystem
  obtain ⟨N,u,h⟩ := (Side.sum M K 1).algebraic_independent_le_card
  change Hom (Side.P M K) N.toSubmoduleSystem at u
  let f : LocalExtensions.Frame T N := {
    j X := u.app _ (Side.put M K X)
    zero := fun i _ => by rw [Side.zero,map_bot]
    add := fun x y => by rw [Side.plus,map_sup]
    image := fun t _ x => by rw [Side.image,Hom.app_map]
    pull := fun t _ _ x y => by rw [Side.pull,map_inf,Hom.app_comap]
    rel := fun x y => (h _ _ _).trans (Side.keep M K 1 _ _) }
  exact ⟨N,⟨f⟩,fun n =>
    (keep (M:=Side.sum M K 1) (N:=N.toMeasuredSubmoduleSystem) u h n).trans (add M K n)⟩

def audit (A : ArithmeticGaussianGeometry) (p : Nat.Primes) := record (place A p).toMeasuredSubmoduleSystem

theorem invariant {u : Triple A B} (e : Embeds A B u) (p : Nat.Primes) (n : ℤ) :
    audit B p n = audit A p n :=
  keep (M:=(place A p).toMeasuredSubmoduleSystem) (N:=(place B p).toMeasuredSubmoduleSystem) (u.2 p) (e.2 p).2.1 n

theorem after (A : ArithmeticGaussianGeometry) (w : Atlas A) (p : Nat.Primes) (n : ℤ) :
    audit (Modify.reduced A w) p n = record (w.N p).toMeasuredSubmoduleSystem n :=
  (invariant (MinimalSystems.canonical (Modify.raw A w)) p n).symm

theorem vanishes (a : CoveredGeometry.Divisible A) (p : Nat.Primes) {n : ℤ} (h : n ≠ 0) :
    audit A p n = (0,0) := by
  obtain ⟨l,r⟩ := (a p).tests Unit n h
  unfold audit record loss nullity mul
  rw [l,r,(place A p).rel_eq_zero_rel_identity,(place A p).rel_eq_zero_rel_identity]
end Depth

end HeightTest
