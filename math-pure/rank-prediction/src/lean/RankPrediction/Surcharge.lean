module

public import RankPrediction.Shared

@[expose] public section
noncomputable section
namespace RankPrediction

def extra (a V : ℝ) := max (a-V) 0

theorem covers_middle {a V x : ℝ} (ha : a ≤ 1/2) (hp : 0 ≤ V) (hx : 0 ≤ x)
    (h : x ≤ 1-V) : |x-extra a V| ≤ 1-a := by
  rw [abs_le, extra]
  rcases le_total (a-V) 0 with e|e
  · rw [max_eq_right e]
    constructor <;> linarith
  rw [max_eq_left e]
  constructor <;> linarith

theorem size_middle {a V : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) (hp : 0 ≤ V) :
    extra a V ≤ max (1-2*V) 0 * a := by
  have h : 1-2*V ≤ max (1-2*V) 0 := le_max_left _ _
  unfold extra
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h ha)
    nlinarith [mul_le_mul_of_nonneg_left hu hp]
  exact mul_nonneg (le_max_right ..) ha

theorem leftover {ι : Type*} (l : Finset ι) (a : ι → ℝ) {V : ℝ}
    (pos : 0 ≤ V) (hb : ∀ i ∈ l, 0 ≤ a i ∧ a i ≤ 1/2)
    (allow : ∑ i ∈ l, a i ≤ 1) :
    (∑ i ∈ l, extra (a i) V) + min V (1-V) ≤ 1 - V := by
  have h : ∑ i ∈ l, extra (a i) V ≤ max (1-2*V) 0 := by
    calc
      _ ≤ ∑ i ∈ l, max (1-2*V) 0 * a i :=
        Finset.sum_le_sum fun i hi => size_middle (hb i hi).1 (hb i hi).2 pos
      _ = max (1-2*V) 0 * ∑ i ∈ l, a i := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_of_le_one_right (le_max_right ..) allow
  rcases le_total (1-2*V) 0 with e|e
  · rw [max_eq_right e] at h
    linarith [min_le_right V (1-V)]
  rw [max_eq_left e] at h
  linarith [min_le_left V (1-V)]

theorem combined {ι κ : Type*} (l : Finset ι) (f : Finset κ)
    (a : ι → ℝ) (v : κ → ℝ) {V : ℝ}
    (pos : 0 < V) (top : V ≤ 1) (hb : ∀ i ∈ l, 0 ≤ a i ∧ a i ≤ 1/2)
    (allow : ∑ i ∈ l, a i ≤ 1) (base : ∑ i ∈ f, v i ≤ V) :
    V + (∑ i ∈ l, extra (a i) V) + (∑ i ∈ f, share (1-V) (v i) (v i/V)) ≤ 1 := by
  linarith [leftover l a pos.le hb allow, share_sum f v base pos (sub_nonneg.mpr top)]

theorem skipped {ι : Type*} (l : Finset ι) (a assigned : ι → ℝ)
    (total : ∑ i ∈ l, assigned i ≤ 1)
    (valid : ∀ i ∈ l, |1-assigned i| ≤ 1-a i) : ∑ i ∈ l, a i ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) total
  intro i hi
  linarith [(le_abs_self _).trans (valid i hi)]

theorem no_positive_nodes {ι : Type*} (l : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ l, 0 ≤ a i) :
    ∑ i ∈ l, extra (a i) 0 = ∑ i ∈ l, a i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [extra, max_eq_left (h i hi)]

theorem saved_cost {ι : Type*} [DecidableEq ι] (univ omitted : Finset ι) (d : ι → ℝ)
    {base paid saving : ℝ} (sub : omitted ⊆ univ)
    (pay : base + ∑ i ∈ univ \ omitted, d i ≤ paid)
    (cap : ∑ i ∈ omitted, d i ≤ saving) :
    base + (∑ i ∈ univ, d i) - saving ≤ paid := by
  linarith [Finset.sum_sdiff sub (f := d)]

end RankPrediction
