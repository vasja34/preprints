module

public import History.Rate

@[expose] public section

namespace History
noncomputable section
open MeasureTheory Real Set Filter Topology
variable {E : Type} [Lattice E] [OrderTop E] {d : Measure E} {Q φ : ℝ → ℝ}

/-- The real parameter is a common threshold. All the calibrated windows
and the comparison with the full two-bit question refer to the same cuts.
The two quantiles are supplied, not numerically searched. -/
structure Paths (d : Measure E) (Q φ : ℝ → ℝ) where
  normal : Normal Q φ
  centre : Q 0 = 1/2
  s : ℝ
  third : Q s = 1/3
  c : ℝ
  nonneg : 0 ≤ c
  eighth : Q c = 1/8
  family : ∀ p : ℝ, 0 < p → p ≤ 1/2 → Pair d p
  compare : ∀ (u v : ℝ) (_hu : 0 ≤ u) (hp : 0 < Q u) (hq : Q u ≤ 1/2),
    ∃ H : E, d.d H = Q v ∧ ∀ r, r ≠ Row.ref →
      Q v - d.d (H ⊓ (family (Q u) hp hq).B.cuts.u r) =
        ∫ z in Ioi v, φ z * Q (z - √2*u)

variable (P : Paths d Q φ)
def tuned := P.family (1/8) (by norm_num) (by norm_num)
def centrePair := P.family (1/2) (by norm_num) le_rfl

theorem centre_comparison : Nonempty (Comparison (centrePair P).B.cuts (1/3) (1/18)) := by
  have hp := P.normal.pos 0
  have hq := P.centre.le
  have aux := P.compare 0 P.s le_rfl hp hq
  revert aux
  generalize he : Q 0 = p at hp hq ⊢
  have eq : p = 1/2 := he.symm.trans P.centre
  clear he
  subst p
  intro aux
  obtain ⟨H,m,l⟩ := aux
  rw [P.third] at m l
  refine ⟨⟨H,m,?_⟩⟩
  intro r hr
  specialize l r hr
  simp only [mul_zero, sub_zero] at l
  rw [loss_integral P.normal, P.third] at l
  unfold centrePair
  linarith

def baseline : Baseline d :=
  ⟨centrePair P, Classical.choice (centre_comparison P)⟩

def profile (ab : Bool) (u : ℝ) : ℝ :=
  if hu : 0 ≤ u then
    let T := P.family (Q u) (P.normal.pos u) ((P.normal.anti hu).trans_eq P.centre)
    triple (if ab then T.A.cuts else T.B.cuts)
  else 0

theorem rare_bounds (u : ℝ) (hu : 0 ≤ u) :
    (1-3*Q P.c) * Q (√2*u + P.c) ≤ profile P false u ∧
    profile P false u ≤ Q u ^ 2 := by
  let T := P.family (Q u) (P.normal.pos u) ((P.normal.anti hu).trans_eq P.centre)
  obtain ⟨H, m, l⟩ := P.compare u (√2*u + P.c) hu (P.normal.pos u)
    ((P.normal.anti hu).trans_eq P.centre)
  let cmp : Comparison T.B.cuts (Q (√2*u+P.c)) (Q P.c * Q (√2*u+P.c)) :=
    ⟨H, m, fun r hr => (l r hr).trans_le (shifted_loss P.normal (√2*u) P.c)⟩
  have e : profile P false u = triple T.B.cuts := by simp [profile, hu, T]
  rw [e]
  exact ⟨by linarith [guarantee T.B.cuts cmp], triple_upper _⟩

theorem rare_rate (ab : Bool) :
    Tendsto (cost (profile P ab)) atTop (𝓝 (if ab then 3 else 2)) := by
  cases ab
  · exact rate_two P.normal _ P.c (by rw [P.eighth]; norm_num) (rare_bounds P)
  · have r := power_rate P.normal 3
    norm_num at r ⊢
    apply r.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    let T := P.family (Q u) (P.normal.pos u) ((P.normal.anti hu).trans_eq P.centre)
    have eq : profile P true u = triple T.A.cuts := by simp [profile, hu, T]
    unfold cost
    rw [eq, independent _ T.chart]

theorem prediction (ab : Bool) {h : ℕ} (hh : 2 ≤ h) (z : ℝ)
    (err : |z - pool (baseline P) (tuned P) ab true h (key h)| < 43/3072) :
    Tendsto (cost (profile P ab)) atTop (𝓝 (if (h:ℝ) - z > 475/3072 then 3 else 2)) := by
  simp only [(robust _ _ _ hh z err).1]
  exact rare_rate P ab

theorem detection {h : ℕ} (hh : 2 ≤ h) {a : Address} (ok : valid h a) (moved : Bool) :
    pool (baseline P) (tuned P) true moved h a ≠
      pool (baseline P) (tuned P) false moved h a ↔ moved = true ∧ a = key h :=
  one_of_all _ _ hh ok moved

end
end History
