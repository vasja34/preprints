module

public import PathFactorization.Accuracy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compactness of the actual unit marking follows from the two comparisons.
The full flag space need not be locally compact. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction Information
open scoped Classical NNReal

abbrev Codes (I : Support) := ↥{f : Word I × Word I → ℝ | Valid f}

def letters (I : Support) : ℕ := Fintype.card (Word I)

theorem letters_pos (I : Support) : 0 < letters I := Fintype.card_pos

variable (B : GaussianGeometry ℚ) (I : Support)

def draw (s : Codes I) : B.M.F := B.F (extend I (decode s.property))

theorem image_draw : Set.range (draw B I) = original B I := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,extend_on (decode_stair s.property),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨_,valid_times (project_stair hx)⟩,?_⟩
    unfold draw
    rw [decode_times (project_stair hx),extend_project hx]

/-- Explicit local inputs on a fixed block. The metric lower bound and the
common-chain chart data are separate fields of each comparison. -/
def LocalTables : Prop :=
  ∀ (P R : Chain (Word I)), Stair P → Stair R →
    ∃ T : Table, T.Represents P R ∧
      T.energy ≤ dist (B.F (extend I P)) (B.F (extend I R)) ^ 2 ∧
      Nonempty (Charts T (B.F (extend I R)) (B.F (extend I P)) (letters I))

def upperConstant (n : ℕ) : ℝ≥0 :=
  (penalty n * √(Real.log n)).toNNReal

def inverseConstant (n : ℕ) : ℝ≥0 :=
  ((√(Information.minimum n))⁻¹).toNNReal

theorem bounds (D : LocalTables B I) :
    LipschitzWith (upperConstant (letters I)) (draw B I) ∧
    AntilipschitzWith (inverseConstant (letters I)) (draw B I) := by
  have hp := zero_le_one.trans (penalty_ge (letters I))
  have hi : ∀ s t : Codes I,
      dist (draw B I s) (draw B I t) ≤ (upperConstant (letters I) : ℝ) * dist s t ∧
      dist s t ≤ (inverseConstant (letters I) : ℝ) * dist (draw B I s) (draw B I t) := by
    intro s t
    obtain ⟨T,ht,he,⟨h⟩⟩ := D _ _ (decode_stair s.property) (decode_stair t.property)
    constructor
    · rw [upperConstant,Real.coe_toNNReal _ (by positivity),mul_assoc]
      exact (reverse_transport T h).trans
        (mul_le_mul_of_nonneg_left (Table.upper s.property t.property ht) hp)
    · rw [inverseConstant,Real.coe_toNNReal _ (by positivity),mul_comm,← div_eq_mul_inv]
      exact (Table.lower s.property t.property ht).trans
        (div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨dist_nonneg,he⟩) (Real.sqrt_nonneg _))
  exact ⟨LipschitzWith.of_dist_le_mul fun a b => (hi a b).1,
    antilipschitzWith_iff_le_mul_dist.mpr fun a b => (hi a b).2⟩

theorem closed_original (D : LocalTables B I) : IsClosed (original B I) := by
  have hv : IsClosed {f : Word I × Word I → ℝ | Valid f} := valid_closed
  obtain ⟨hu,hl⟩ := bounds B I D
  rw [← image_draw]
  exact hl.isClosed_range hu.uniformContinuous

theorem compact_units (D : LocalTables B I) : IsCompact (units (original B I)) := by
  have hv : IsClosed {f : Word I × Word I → ℝ | Valid f} := valid_closed
  obtain ⟨hu,hl⟩ := bounds B I D
  have : ProperSpace (Codes I) := ProperSpace.of_isClosed hv
  have hh : IsCompact ((draw B I) ⁻¹' Metric.sphere 0 1) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨Metric.isClosed_sphere.preimage hu.continuous,
      hl.isBounded_preimage Metric.isBounded_sphere⟩
  have hc := hh.image hu.continuous
  rw [Set.image_preimage_eq_inter_range,image_draw,Set.inter_comm] at hc
  exact hc

end PathFactorization
