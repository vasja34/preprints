module

public import BeyondFixedMarks.Comparison
public import BeyondFixedMarks.Recovery
public import UnaryHeights.Observations.Examples

@[expose] public section

noncomputable section
namespace BeyondFixedMarks.Local
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {X Y : (place A p).Sub i}
open ArithmeticProofFramework.FiniteMassSubmoduleSystem IntegralRealization

def weakAnswer (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (v : Probe) (b : ℝ) : Prop :=
  rank (M := (A.res p).M) (((A.res p).F RankComparison.path).step b) ≤
    ztest A p (sndZ v.vars Unit) (ev A v.term)

theorem reading (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (v : Probe) (b : ℝ) :
    weakAnswer A p v b ↔ num A (gauge b) ≤ read A p v := by
  rw [weakAnswer,← A.red_step_F p _ b RankComparison.valid,A.rank_red,forced]
  rfl

theorem disagreement (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (b : ℚ) :
    weakAnswer A p (reference b) b ∧ ¬ Above A p (reference b) b := by
  rw [reading,Above,reference_read]
  exact ⟨le_rfl,lt_irrefl _⟩

def Weak (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ v b, weakAnswer A p v b → weakAnswer B p v b

theorem weak_iff : Weak A B p ↔ Transfers A B p := by
  rw [RankComparison.transfer_iff]
  simp only [Weak,reading]
  constructor
  · intro h v
    by_contra! g
    obtain ⟨r,d⟩ := between (RankComparison.bounded B p v).1 g (RankComparison.bounded A p v).2
    exact (d B).1.not_ge (h v r (d A).2.le)
  · intro h v b t
    rw [calibrate] at t ⊢
    exact t.trans (h v)

theorem weak_local : Weak A B p ↔ (∃! f : RankComparison.Arrow A B, Geometric A B f) ∧
    ∀ i [Fintype i], ∃! v : Window A p i ≃o Window B p i, Extends v := by
  rw [← one_place,read_order,ranking_iff,weak_iff]

theorem weak_global (a : Entire A) (b : Entire B) :
    (∀ q, Weak A B q) ↔ ∃! u : Family A B, Global A B u := by
  rw [← global_iff a b]
  simp only [Spectrum,weak_iff,ranking_iff]

theorem weak_agree : Weak A B p ↔ Agree A B p := by
  rw [← exactly,read_order,ranking_iff,weak_iff]

theorem moves_test {v : Window A p i ≃o Window B p i} (e : Extends v)
    (n : ℕ) (U : Presentation i) :
    (v (include_presentation (exact_test A p n U))).val = test B p n U := by
  have k : include_presentation (exact_test A p n U) = node A p (as_word n U) :=
    Subtype.ext (word_eq _ _ _ _).symm
  rw [k,e.on_words]
  exact word_eq _ _ _ _

theorem moves_cost {v : Window A p i ≃o Window B p i} (e : Extends v)
    (Z : Window A p i) (n : ℕ) (U : Presentation i) :
    (place B p).rel (v Z).val (test B p n U) = (place A p).rel Z.val (test A p n U) := by
  rw [← word_eq,← word_eq]
  have a := e.measured Z (node A p (as_word n U))
  rw [e.on_words] at a
  exact a

theorem all_shifts (h : Weak A B p) :
    Equal A B p ↔ LocalStep A B p := (step (rational (weak_iff.mp h))).symm

theorem check_every_place (hs : ∀ q, Weak A B q) :
    code A ⊆ code B ↔ ∀ q, LocalStep A B q := by
  rw [HeightTest.subset]
  exact forall_congr' fun q => all_shifts (hs q)

end BeyondFixedMarks.Local
