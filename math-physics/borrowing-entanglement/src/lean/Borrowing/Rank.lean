module

public import Borrowing.Envelope
public import Borrowing.Modular

@[expose] public section

/-! Common orderings and the rank test. Each step pair has a Gaussian presentation. -/
noncomputable section
namespace Borrowing
open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {ι σ E F : Type*} [Fintype ι] [Fintype σ] [Lattice E] [Lattice F] [OrderBot F]
  {n : ℕ} {q : ι → ℕ} [∀ j, NeZero (q j)] {w : Catalyst n}
  {δ : Dimension E} {ε : Dimension F} {v : σ → E → F} {U V : σ → E}
  {a : σ → ι → ℝ} {t : σ → ℝ}

/-- These three equalities are measurements, before taking any difference or estimate. -/
def Presented (δ : Dimension E) (U V : σ → E) (q : ι → ℕ) [∀ j, NeZero (q j)]
    (w : Catalyst n) (a : σ → ι → ℝ) (t : σ → ℝ) : Prop :=
  ∀ i, let A := upperStep (before q w (a i)) (t i)
       let B := upperStep (after q w (a i)) (t i)
       let μ := stdGaussian (Layers n q)
       δ.size (U i) = μ.real A ∧ δ.size (V i) = μ.real B ∧ δ.size (U i ⊓ V i) = μ.real (A ∩ B)

omit [Fintype σ] in
theorem presented_loss (ha : ∀ i j, 0 ≤ a i j) (hp : Presented δ U V q w a t) (i : σ) :
    δ.size (U i)-δ.size (U i ⊓ V i) ≤ arccos (correlation q w (a i))/(2*π) ∧
    δ.size (V i)-δ.size (U i ⊓ V i) ≤ arccos (correlation q w (a i))/(2*π) := by
  obtain ⟨h1,h2,h3⟩ := hp i
  obtain ⟨hr,hr',hc,he⟩ := grouped_gram q w (ha i)
  rw [h1,h2,h3,step_difference,Set.inter_comm,step_difference]
  exact ⟨gaussian_angle hr hr' hc he (t i),
    gaussian_angle hr hr' (by rw [real_inner_comm,he,hc]) he.symm (t i)⟩

theorem rank_angle (hv : ColumnMaps δ ε v) (ha : ∀ i j, 0 ≤ a i j)
    (hp : Presented δ U V q w a t) :
    |imageRank ε v U - imageRank ε v V| ≤
      ∑ i ∈ univ.filter (fun i => 0 < ∑ j, a i j), arccos (correlation q w (a i))/(2*π) := by
  rw [sum_filter_of_ne (f:=fun i => arccos (correlation q w (a i))/(2*π)) (s:=univ) (p:=fun i => 0 < ∑ j, a i j) (by
    intro i _ h
    refine lt_of_le_of_ne (sum_nonneg fun j _ => ha i j) ?_
    intro hz
    simp [correlation,hz.symm] at h)]
  exact rank_by_column hv (presented_loss ha hp)

theorem zero_variance_rank (hv : ColumnMaps δ ε v) (ha : ∀ i j, 0 ≤ a i j)
    (hp : Presented δ U V q w a t) (hz : ∀ i, ∑ j, a i j = 0) :
    imageRank ε v U = imageRank ε v V := by
  have h := rank_angle hv ha hp
  simp [hz] at h
  exact sub_eq_zero.mp h

variable [Nonempty ι]

def certificate (s : ℕ) (d : ℝ) := (s:ℝ)/π * arcsin (d/2)

theorem rank_certificate (hv : ColumnMaps δ ε v) (ha : ∀ i j, 0 ≤ a i j)
    (hp : Presented δ U V q w a t) :
    |imageRank ε v U - imageRank ε v V| ≤ certificate (Fintype.card σ) (groupDistance q w) := by
  apply (rank_by_column hv (presented_loss ha hp)).trans
  apply (sum_le_sum fun i _ => correlation_angle q w (ha i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,certificate,div_mul_eq_mul_div,mul_div_assoc]

theorem decision_iff {s : ℕ} (hs : 0 < s) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ (s:ℝ)/2)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) :
    certificate s d ≤ e ↔ d ≤ 2*sin (π*e/s) := by
  have hp := pi_pos
  have hs' : (0:ℝ) < s := by positivity
  have ht : π*e/s ≤ π/2 := by
    rw [div_le_iff₀ hs']
    linarith only [mul_le_mul_of_nonneg_left he' hp.le]
  have ht' : -(π/2) ≤ π*e/s := by linarith [show 0 ≤ π*e/s by positivity]
  have h : certificate s d ≤ e ↔ arcsin (d/2) ≤ π*e/s := by
    rw [certificate,div_mul_eq_mul_div,div_le_iff₀ hp,le_div_iff₀ hs']
    constructor <;> intro h <;> linarith
  rw [h,← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  exact ⟨fun h => by
    simpa only [sin_arcsin (show -1 ≤ d/2 by linarith) (show d/2 ≤ 1 by linarith)] using
      sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin _) ht h,
    fun h => (arcsin_le_arcsin h).trans_eq (arcsin_sin ht' ht)⟩

end Borrowing
