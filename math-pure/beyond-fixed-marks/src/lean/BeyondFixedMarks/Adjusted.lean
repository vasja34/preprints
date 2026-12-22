module

public import BeyondFixedMarks.Profile

@[expose] public section

/-! From a numerical profile and the mutual tests to a sequence of names. -/

noncomputable section
namespace BeyondFixedMarks.Local
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {i : Type} [Fintype i]
  {X Y : (place A p).Sub i}

/-- The data and the selection below do not contain the submodule being recovered. -/
abbrev Row (i : Type) [Fintype i] := Presentation i → ℝ≥0∞

def cleaned (p : Nat.Primes) (r : Row i) (U : Presentation i) : ℝ≥0∞ :=
  r U - r (Presentation.shifted p 0 (RankComparison.full i))

def adjusted (p : Nat.Primes) (s r : Row i) : ℝ≥0∞ :=
  ⨆ U, s U - cleaned p r U

def score (p : Nat.Primes) (r : Row i) (table : Presentation i → Row i)
    (U : Presentation i) : ℝ≥0∞ :=
  adjusted p (table U) r + cleaned p r U

def pick (p : Nat.Primes) (r : Row i) (table : Presentation i → Row i) (k : ℕ) :
    Presentation i := by
  classical
  exact if h : ∃ U, score p r table U < (1/2 : ℝ≥0∞)^k then h.choose
    else Presentation.shifted p 0 (RankComparison.full i)

def costs (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) (X : (place A p).Sub i) :
    Row i := fun U => (place A p).rel X (destination A p n w U)

def mutualCosts (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) :
    Presentation i → Row i := fun U => costs A p n w (destination A p n w U)

theorem visible_floor (n w : ℕ) (Y : (place A p).Sub i) :
    floorAt A p i n ≤ visible A p n w Y :=
  le_inf le_sup_right (sub_add_cancel_sub_nonneg_le
    ((neg_nonpos.mpr (Nat.cast_nonneg w)).trans (Nat.cast_nonneg n)) h_ss_identity_mem)

theorem cleaned_eq (n w : ℕ) (a : Near A p (tube A p n Y)) (U : Presentation i) :
    cleaned p (costs A p n w Y) U = costs A p n w (visible A p n w Y) U := by
  have b : ceilingAt A p i w ∈ (place A p).L i := h_s_tendsto_mem _ ((place A p).pow_mem i)
  rw [cleaned,costs,costs,← shifted_cost Y n w U,← shifted_cost Y,ceiling_test,
    through _ (range_at A p n w U).2,ENNReal.add_sub_cancel_left (rel_distinct_s_membership a.lat b)]
  rfl

theorem adjusted_eq (X : (place A p).Sub i) (n w : ℕ) (a : Near A p (tube A p n Y)) :
    adjusted p (costs A p n w X) (costs A p n w Y) =
    (place A p).rel (tube A p n X) (visible A p n w Y) := by
  let Q := visible A p n w Y
  have b : tube A p n Q = Q := sup_eq_left.mpr (visible_floor n w Y)
  have c : Q ≤ ceilingAt A p i w := inf_le_right
  obtain ⟨u,t⟩ := approach n w a
  have h : Near A p (tube A p n Q) := by
    rw [b]
    exact ⟨fun k => displaced n w (u k),t.congr fun k => (displaced_eq _ _ _ _ _).symm⟩
  have d := at_ceiling X n w h
  rw [visible,b,inf_eq_left.mpr c,(place A p).rel_eq_zero_of_le c,tsub_zero] at d
  unfold adjusted
  simp only [cleaned_eq n w a]
  exact d

theorem bounds (X : (place A p).Sub i) (n w : ℕ) (a : Near A p (tube A p n Y)) :
    let D := adjusted p (costs A p n w X) (costs A p n w Y)
    let B := ceilingAt A p i w
    let V := tube A p n X
    let W := tube A p n Y
    let T := place A p
    D - min (T.rel V B) (T.rel W B) ≤ T.rel V W ∧ T.rel V W ≤ D := by
  let T := place A p
  let V := tube A p n X
  let W := tube A p n Y
  let B := ceilingAt A p i w
  dsimp only
  rw [adjusted_eq X n w a]
  refine ⟨tsub_le_iff_right.mpr ?_,T.rel_bound V inf_le_left⟩
  have u := T.rel_bound_trans V W (W ⊓ B)
  rw [T.rel_inf W B] at u
  have v : T.rel V (W ⊓ B) ≤ T.rel V W + T.rel V B := by
    rw [through V (show W ⊓ B ≤ B from inf_le_right),add_comm]
    exact add_le_add_left (T.rel_bound_to_measured_submodule_system V W B) _
  rcases le_total (T.rel V B) (T.rel W B) with l|l
  · rw [min_eq_left l]; exact v
  · rw [min_eq_right l]; exact u

theorem read_both (n w : ℕ) (a : Near A p (tube A p n X)) (b : Near A p (tube A p n Y))
    (h : tube A p n X ≤ ceilingAt A p i w ∨ tube A p n Y ≤ ceilingAt A p i w) :
    adjusted p (costs A p n w X) (costs A p n w Y) =
        (place A p).rel (tube A p n X) (tube A p n Y) ∧
    adjusted p (costs A p n w Y) (costs A p n w X) =
        (place A p).rel (tube A p n Y) (tube A p n X) := by
  have f := bounds X n w b
  have g := bounds Y n w a
  dsimp only at f g
  rcases h with h|h <;> rw [(place A p).rel_eq_zero_of_le h] at f g <;>
    simp only [zero_le, min_eq_left, min_eq_right, tsub_zero] at f g <;>
    exact ⟨le_antisymm f.1 f.2,le_antisymm g.1 g.2⟩

theorem score_eq (n w : ℕ) (a : Near A p (tube A p n Y)) (U : Presentation i) :
    score p (costs A p n w Y) (mutualCosts A p n w) U =
      edist (destination A p n w U) (visible A p n w Y) := by
  have h : tube A p n (destination A p n w U) = destination A p n w U :=
    sup_eq_left.mpr (range_at A p n w U).1
  rw [score, mutualCosts,adjusted_eq _ n w a,cleaned_eq n w a,h,edist_eq_rel]
  rfl

theorem pick_bound (n w : ℕ) (a : Near A p (tube A p n Y)) (k : ℕ) :
    edist (destination A p n w (pick p (costs A p n w Y) (mutualCosts A p n w) k))
      (visible A p n w Y) < (1/2 : ℝ≥0∞)^k := by
  obtain ⟨u,t⟩ := approach n w a
  have h : ∃ U, score p (costs A p n w Y) (mutualCosts A p n w) U < (1/2 : ℝ≥0∞)^k := by
    obtain ⟨j,hj⟩ := (EMetric.tendsto_nhds.mp t ((1/2 : ℝ≥0∞)^k) (pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))).exists
    exact ⟨u j,(score_eq n w a (u j)).trans_lt hj⟩
  rw [← score_eq n w a,pick,dite_eq_left h]
  exact h.choose_spec

theorem selection (n w : ℕ) (a : Near A p (tube A p n Y)) :
    Tendsto (fun k => destination A p n w
      (pick p (costs A p n w Y) (mutualCosts A p n w) k)) atTop (𝓝 (visible A p n w Y)) := by
  apply EMetric.tendsto_nhds.mpr
  intro ε h
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2 : ℝ≥0∞) < 1)
  filter_upwards [(tendsto_order.mp t).2 ε h] with k hk
  exact (pick_bound n w a k).trans hk

end BeyondFixedMarks.Local

