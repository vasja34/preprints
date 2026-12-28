module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace FiniteMarks

open Set Filter Topology

def charged (w : ℕ → ℝ) (b : ℕ → Bool) (v : Bool) (i : ℕ) : ℝ :=
  if b i = v then w i else 0

def side (w : ℕ → ℝ) (b : ℕ → Bool) (v : Bool) : ℝ :=
  ∑' i, charged w b v i

def risk (w : ℕ → ℝ) (b : ℕ → Bool) : ℝ :=
  max (side w b true) (side w b false)

variable {w : ℕ → ℝ}

theorem continuous_side (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (v : Bool) :
    Continuous (fun b => side w b v) := by
  refine continuous_tsum (f:=fun i b => charged w b v i) ?_ hs ?_
  · intro i
    exact (continuous_of_discreteTopology (f:=fun z : Bool => if z = v then w i else 0)).comp
      (continuous_apply i)
  intro i b
  unfold charged
  rw [Real.norm_eq_abs]
  split <;> simp [abs_of_nonneg (hw i), hw i]

theorem minimizing (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    ∃ b, ∀ t, risk w b ≤ risk w t := by
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((continuous_side hw hs true).max (continuous_side hw hs false)).continuousOn
  exact ⟨b,fun t => hb (mem_univ t)⟩

theorem side_paid (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (b : ℕ → Bool) (v : Bool) :
    Summable (charged w b v) := by
  apply Summable.of_nonneg_of_le _ _ hs
  · intro i
    unfold charged
    split <;> simp [hw]
  intro i
  unfold charged
  split <;> simp [hw]

theorem split_risk (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (b : ℕ → Bool) :
    (∑' i, w i) / 2 ≤ risk w b := by
  have h : side w b true + side w b false = ∑' i, w i := by
    unfold side
    rw [← (side_paid hw hs b true).tsum_add (side_paid hw hs b false)]
    exact tsum_congr (fun i => by cases h : b i <;> simp [charged,h])
  unfold risk
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  rw [← h]
  linarith [le_max_left (side w b true) (side w b false),
    le_max_right (side w b true) (side w b false)]

-- Shared answers on every finite list allow different decisions for different lists.
theorem finite_obstructions (hw : ∀ i, 0 ≤ w i) (hs : Summable w) {R : ℝ}
    (blocked : ∀ n, ∃ b : ℕ → Bool, ∀ v,
        ∑ i ∈ Finset.range n, charged w b v i ≤ R) :
    ∃ b, risk w b ≤ R ∧ ∀ t, risk w b ≤ risk w t := by
  obtain ⟨b,hb⟩ := minimizing hw hs
  refine ⟨b,?_,hb⟩
  have hl : Tendsto (fun n => R + ((∑' i, w i) - ∑ i ∈ Finset.range n, w i)) atTop (𝓝 R) := by
    simpa using tendsto_const_nhds (x:=R) |>.add
      ((tendsto_const_nhds (x:=∑' i, w i)).sub hs.hasSum.tendsto_sum_nat)
  apply ge_of_tendsto' hl
  intro n
  obtain ⟨t,ht⟩ := blocked n
  apply le_trans (hb t)
  have both (v : Bool) : side w t v ≤ R + ((∑' i, w i) - ∑ i ∈ Finset.range n, w i) := by
    have sc := side_paid hw hs t v
    have debt : ∑' i, charged w t v (i+n) ≤ ∑' i, w (i+n) := by
      refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff n).2 sc)
        ((summable_nat_add_iff n).2 hs)
      unfold charged
      split <;> simp [hw]
    unfold side
    linarith [ht v, sc.sum_add_tsum_nat_add n, hs.sum_add_tsum_nat_add n]
  exact max_le (both true) (both false)

theorem stopping_mass {R : ℝ}
    (pair : ∀ δ : ℝ, 0 < δ → ∃ a b : ℝ, 1 - δ ≤ a + b ∧ a ≤ R ∧ b ≤ R) :
    1 / 2 ≤ R := by
  by_contra! h
  obtain ⟨a,b,h₀,h₁,h₂⟩ := pair (1 / 2 - R) (by linarith)
  linarith

theorem restarts {α : ℝ} (h : 0 < α) (h' : α ≤ 1) (tail : ℕ → ℝ)
    (start : tail 0 = 1) (step : ∀ n, tail (n+1) = (1-α) * tail n) :
    (∀ n, tail n = (1-α)^n) ∧ Tendsto tail atTop (𝓝 0) ∧ (∑' n, tail n) = 1 / α := by
  have E : tail = fun n => (1-α)^n := by
    ext n
    induction n with
    | zero => simp [start]
    | succ k ih => rw [step,ih,pow_succ']
  rw [E]
  exact ⟨fun _ => rfl, tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith),
    by rw [tsum_geometric_of_lt_one (by linarith) (by linarith),sub_sub_cancel,one_div]⟩

end FiniteMarks
