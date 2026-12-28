module

public import PathFactorization.Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Whole-path descent and the exact factorization criterion. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Table
open scoped NNReal Classical

variable {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E]

/-- Data for one competitor. The alphabet and the tables can change with the competitor.
For the swap only the lower transport bound is required. -/
structure CopyData (n : ℕ) (original : Set E) (z fresh : E) where
  X : Type
  W : Type
  [finiteX : Fintype X]
  [finiteW : Fintype W]
  [inhabitedW : Nonempty W]
  letters : Fintype.card X = n
  chain : Chain (X × W)
  restrict : W → E
  supported : ∀ w, restrict w ∈ original
  joint : Table
  single : W → Table
  law : joint.Represents (lifted chain W) (swapped chain)
  entropic : joint.energy ≤ dist z fresh ^ 2
  lawSection : ∀ w, (single w).Represents chain (lifted (sectionChain chain w) W)
  charts : ∀ w, Charts (single w) (restrict w) z n

attribute [local instance] CopyData.finiteX CopyData.finiteW CopyData.inhabitedW

theorem copy_descent {z fresh : E} {n : ℕ} {original : Set E}
    (D : CopyData n original z fresh) :
    ∃ w ∈ original, dist z w ≤ penalty n * dist z fresh := by
  obtain ⟨w,h⟩ := D.joint.one_section D.chain D.single D.law D.lawSection
  refine ⟨D.restrict w,D.supported w,(reverse_transport _ (D.charts w)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨dist_nonneg,h.trans D.entropic⟩)
    (le_trans zero_le_one (penalty_ge n))

def lossFactor (n : ℕ) := 1 + 2 * penalty n

theorem loss_factor_pos (n : ℕ) : 0 < lossFactor n := by
  unfold lossFactor
  linarith [penalty_ge n]

def Fixes (S : Set E) (f : E → E) : Prop :=
  Isometry f ∧ (∀ a : ℝ≥0, ∀ x, f (a • x) = a • f x) ∧ ∀ x ∈ S, f x = x

/-- Structural hypotheses on the given marking. No bound on a helper word appears. -/
structure Block (n : ℕ) (original marks : Set E) : Prop where
  included : original ⊆ marks
  closed : IsClosed original
  copies : ∀ z ∈ marks, ∃ f, Fixes original f ∧ Nonempty (CopyData n original z (f z))

variable {n : ℕ} {original marks : Set E}

/-- The relevant action only has to supply a fresh copy of each competitor.
An arbitrary further isometry need not fix the test point. -/
def FreshAt (n : ℕ) (original marks : Set E) (u : E) : Prop :=
  ∀ z ∈ marks, ∃ f, Fixes original f ∧ f u = u ∧ Nonempty (CopyData n original z (f z))

theorem descend_of_copies {u : E} (hu : FreshAt n original marks u)
    {z : E} (hz : z ∈ marks) :
    ∃ w ∈ original, dist u w ≤ lossFactor n * dist u z := by
  obtain ⟨f,hf,hfu,⟨D⟩⟩ := hu z hz
  obtain ⟨w,hw,hd⟩ := copy_descent D
  have hx : dist u (f z) = dist u z := by
    calc
      _ = dist (f u) (f z) := by rw [hfu]
      _ = _ := hf.1.dist_eq _ _
  have h₁ : dist z (f z) ≤ 2 * dist u z := by
    linarith [dist_triangle z u (f z), dist_comm z u]
  refine ⟨w,hw,(dist_triangle u z w).trans ?_⟩
  unfold lossFactor
  linarith [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (penalty_ge n))]

theorem descend (B : Block n original marks) {u : E}
    (hu : ∀ f, Fixes original f → f u = u) {z : E} (hz : z ∈ marks) :
    ∃ w ∈ original, dist u w ≤ lossFactor n * dist u z := by
  apply descend_of_copies _ hz
  intro y hy
  obtain ⟨f,hf,hc⟩ := B.copies y hy
  exact ⟨f,hf,hu f hf,hc⟩

theorem fixed_closure (B : Block n original marks) {u : E}
    (hu : FreshAt n original marks u) : u ∈ closure marks ↔ u ∈ original := by
  constructor
  · intro h
    rw [← B.closed.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    have hp := loss_factor_pos n
    obtain ⟨z,hz,h₁⟩ := Metric.mem_closure_iff.mp h _ (div_pos hε hp)
    obtain ⟨w,hw,h₂⟩ := descend_of_copies hu hz
    exact ⟨w,hw,h₂.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hp).mp h₁)⟩
  · exact fun h => subset_closure (B.included h)

variable {ι : Type*} [Nonempty ι] {v : ι → E} {c : ℝ}

theorem attenuation (B : Block n original marks)
    (hv : ∀ i, v i ∈ original) (hc : IsLUB (scores v marks) c)
    (hd : 0 < depth v) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ w ∈ original, δ ≤ dist (direction v) w) :
    c ≤ depth v * (1 - (δ / lossFactor n)^2 / 2) := by
  refine hc.2 ?_
  rintro a ⟨z,hz,hu,ha⟩
  have hfix : ∀ f, Fixes original f → f (direction v) = direction v :=
    fun f hf => direction_fixed v hf.1 hf.2.1 (fun i => hf.2.2 _ (hv i))
  obtain ⟨w,hw,hw'⟩ := descend B hfix hz
  have hp := loss_factor_pos n
  have h₁ : δ / lossFactor n ≤ dist z (direction v) := by
    rw [div_le_iff₀ hp, dist_comm z, mul_comm]
    exact (hsep w hw).trans hw'
  apply (quadratic_bound v hd hu ha).trans
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hδ hp.le) h₁ 2) (by norm_num : (0:ℝ) ≤ 2)) 1) hd.le

theorem exact_factorization (B : Block n original marks) (hv : ∀ i, v i ∈ original)
    (hc : IsLUB (scores v marks) c) (hd : 0 < depth v) :
    c = depth v ↔ direction v ∈ original := by
  constructor
  · intro he
    by_contra h
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp B.closed.isOpen_compl (direction v) h
    have hs : ∀ w ∈ original, δ ≤ dist (direction v) w := by
      intro w hw
      rw [dist_comm]
      exact le_of_not_gt fun hlt => hball (Metric.mem_ball.mpr hlt) hw
    have hi := attenuation B hv hc hd hδ.le hs
    have ht := div_pos hδ (loss_factor_pos n)
    nlinarith [mul_pos hd (pow_pos ht 2)]
  · intro h
    refine le_antisymm (hc.2 ?_) (hc.1 ⟨_,B.included h,unit_direction v hd,direction_clears v hd⟩)
    rintro a ⟨z,_,hz,ha⟩
    exact ambient_bound v hz ha
end PathFactorization
