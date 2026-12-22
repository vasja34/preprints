module

public import UnaryHeights.Observations.Sign
public import UnaryHeights.Finite.Coordinate

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

def Line (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ x : Word Unit, 0 < x.height A p → 0 < x.height B p

theorem unary (h : Line A B p) (x : Word Unit) : x.height A p ≤ x.height B p := by
  by_contra! g
  obtain ⟨q,l,r⟩ := exists_rat_btwn g
  have t := h (.move (q / Fintype.card Unit) x)
  rw [Word.test,Word.test] at t
  exact (not_lt_of_ge l.le) (sub_pos.mp (t (sub_pos.mpr r)))

theorem converge {T : ClosedSubmoduleSystem} {Z : T.Sub i} (z : Z ∈ T.L i) {s : ℕ → T.Sub i}
    (t : Tendsto s atTop (𝓝 Z)) :
    Tendsto (fun n => T.toLatticeSystem.logIndex (s n)) atTop (𝓝 (T.toLatticeSystem.logIndex Z)) :=
  ((ENNReal.tendsto_toReal (T.fin Z z).1).comp (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel t tendsto_const_nhds)).sub
    ((ENNReal.tendsto_toReal (T.fin Z z).2).comp (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel tendsto_const_nhds t))

theorem on_line (h : Line A B p) {X : (place A p).Sub Unit} {Y : (place B p).Sub Unit}
    (m : Both A B p X Y) :
    (place A p).toLatticeSystem.logIndex X ≤ (place B p).toLatticeSystem.logIndex Y := by
  obtain ⟨u,a,b⟩ := m.approx
  exact le_of_tendsto_of_tendsto' (converge m.lat a) (converge m.flip.lat b)
    (fun n => unary h (u n))

theorem split_off [DecidableEq i] [DecidableEq k] (e : i ≃ (k ⊕ Unit)) :
    ∃ (j : Matrix i k ℤ) (f : Matrix Unit i ℤ) (r : Matrix k i ℤ) (s : Matrix i Unit ℤ),
    r * j = 1 ∧ f * s = 1 ∧ j * r + s * f = 1 ∧ f * j = 0 := by
  let a := coordinate e
  exact ⟨a.includeRest, a.projectLast, a.projectRest, a.includeLast,
    a.rest, a.last, a.decomposition, a.orthogonal⟩

end HeightTest
