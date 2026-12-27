module

public import History.Integral
public import History.Reduction
public import History.Paths

@[expose] public section

/-! Supply rational disjoint products and separate comparisons on one
residue space. The display below inserts actual scaled columns. Its
test, including the swap and the error bound, follows by translation. -/
namespace History
noncomputable section
open Row
variable {R E : Type} [Lattice R] [OrderTop R] [Lattice E] [OrderTop E]
variable {v : Measure R} {d : Measure E} {p : ℝ} {red : Reduction v d}

structure Apparatus (red : Reduction v d) (p : ℝ) where
  chart : Chart red p
  F : Type
  [latF : Lattice F]
  [topF : OrderTop F]
  field : FieldRows d (calibrated chart).u F
  B : Panel → ℕ → Type
  [latB : ∀ J k, Lattice (B J k)]
  [boundB : ∀ J k, BoundedOrder (B J k)]
  tower : ∀ J k, 0 < k → Tower field (B J k) k (rows J)
  columns : ∀ J k hk, Columns (assemble (tower J k hk))

attribute [instance] Apparatus.latF Apparatus.topF Apparatus.latB Apparatus.boundB

def toRun (D : Apparatus red p) : Run d p where
  cuts := calibrated D.chart
  F := D.F
  f := D.field
  B := D.B
  window J k hk := assemble (D.tower J k hk)

def imageLength (D : Apparatus red p) (h : ℕ) (a : Address) : ℝ :=
  if hk : 0 < a.k then
    let T := D.tower a.panel a.k hk
    let denominator := inserted (D.columns a.panel a.k hk) h a.j
    T.mass (T.filled a.i ⊔ denominator) - T.mass denominator
  else 0

variable {h : ℕ} {a : Address}
theorem image_eq_read (D : Apparatus red p) (ok : valid h a) :
    imageLength D h a = read (toRun D) h a := by
  rw [reading _ ok, imageLength, dite_eq_left (show 0 < a.k from ok.1)]
  exact from_columns ok (D.columns a.panel a.k ok.1)

structure TwoCharts (red : Reduction v d) (p : ℝ) where
  A : Apparatus red p
  B : Apparatus red p
  disjoint : ProductTest red (A.chart.u y ⊓ A.chart.u z) (A.chart.u x)

def paired (Z : TwoCharts red p) : Pair d p where
  A := toRun Z.A
  B := toRun Z.B
  chart := split_from_chart Z.A.chart Z.disjoint

variable (S : TwoCharts red (1/2)) (T : TwoCharts red (1/8))

def wired (ab moved : Bool) (h : ℕ) (a : Address) : ℝ :=
  if moved then
    if ab then imageLength T.A h a + imageLength S.B h a
    else imageLength T.B h a + imageLength S.A h a
  else
    if ab then imageLength S.A h a + imageLength S.B h a
    else imageLength S.B h a + imageLength S.A h a

theorem wired_eq (cmp : Comparison (calibrated S.B.chart) (1/3) (1/18))
    (ab moved : Bool) (ok : valid h a) :
    wired S T ab moved h a = pool ⟨paired S,cmp⟩ (paired T) ab moved h a := by
  unfold wired pool
  simp only [image_eq_read _ ok]
  rfl

theorem column_detection (cmp : Comparison (calibrated S.B.chart) (1/3) (1/18))
    (hh : 2 ≤ h) (ok : valid h a) (moved : Bool) :
    wired S T true moved h a ≠ wired S T false moved h a ↔ moved = true ∧ a = key h := by
  rw [wired_eq S T cmp _ _ ok, wired_eq S T cmp _ _ ok]
  exact one_of_all _ _ hh ok moved

theorem column_decision (cmp : Comparison (calibrated S.B.chart) (1/3) (1/18))
    (ab : Bool) (hh : 2 ≤ h) (z : ℝ)
    (err : |z - wired S T ab true h (key h)| < 43/3072) :
    ((h:ℝ) - z > 475/3072 ↔ ab = true) ∧ (h:ℝ) - z ≠ 475/3072 := by
  rw [wired_eq S T cmp _ _ (key_valid hh)] at err
  exact robust _ _ ab hh z err

/-- The two settings are anchored to the very same family used in
the asymptotic conclusion, including all of its calibrated windows. -/
theorem column_prediction {Q φ : ℝ → ℝ} (P : Paths d Q φ)
    (atZero : paired S = centrePair P) (atEighth : paired T = tuned P)
    (ab : Bool) (hh : 2 ≤ h) (z : ℝ)
    (err : |z - wired S T ab true h (key h)| < 43/3072) :
    Filter.Tendsto (cost (profile P ab)) Filter.atTop
      (nhds (if (h:ℝ) - z > 475/3072 then 3 else 2)) := by
  have eq : wired S T ab true h (key h) =
      pool (baseline P) (tuned P) ab true h (key h) := by
    unfold pool baseline
    simp only [← atZero, ← atEighth]
    unfold wired
    simp only [image_eq_read _ (key_valid hh)]
    rfl
  rw [eq] at err
  exact prediction P ab hh z err

end
end History
