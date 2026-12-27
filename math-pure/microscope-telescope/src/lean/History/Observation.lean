module

public import History.Geometry

@[expose] public section

/-! One address always uses the entire prefix of a fixed list. Conceal the
wiring after fixing both runs. All decisions use sums of observed lengths. -/
namespace History
noncomputable section
open Row

structure Address where
  panel : Panel
  k : ℕ
  i : ℕ
  j : ℕ
  deriving DecidableEq, Repr

def valid (h : ℕ) (a : Address) : Prop :=
  1 ≤ a.k ∧ a.k ≤ h ∧ a.i ≤ a.j ∧ a.j ≤ (rows a.panel).length + 1

def key (h : ℕ) : Address := ⟨.xyz, h, 1, 5⟩

theorem key_valid {h : ℕ} (hh : 2 ≤ h) : valid h (key h) := by
  simp [key, valid, rows]
  omega

def active (h : ℕ) (a : Address) : Bool :=
  decide (a.k = h ∧ a.j = (rows a.panel).length + 1)

theorem address_iff (h : ℕ) (a : Address) :
    (active h a = true ∧ a.panel = .xyz ∧ a.i = 1) ↔ a = key h := by
  rcases a with ⟨J,k,i,j⟩
  simp only [active, decide_eq_true_eq, key, Address.mk.injEq]
  constructor
  · rintro ⟨⟨rfl,hj⟩,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,hj⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

variable {E : Type} [Lattice E] [OrderTop E] {d : Measure E} {p : ℝ}

/-- The field is common to the copied rows. The local lattice can change
with panel and depth. One window supplies all source and target stages. -/
structure Run (d : Measure E) (p : ℝ) where
  cuts : Cuts d p
  F : Type
  [latF : Lattice F]
  [topF : OrderTop F]
  f : FieldRows d cuts.u F
  B : Panel → ℕ → Type
  [latB : ∀ J k, Lattice (B J k)]
  window : ∀ J k, 0 < k → Window f (B J k) k (rows J)

attribute [instance] Run.latF Run.topF Run.latB

def read (C : Run d p) (h : ℕ) (a : Address) : ℝ :=
  if hk : 0 < a.k then
    observed (C.window a.panel a.k hk) a.i (active h a)
  else 0

theorem reading (C : Run d p) {h : ℕ} {a : Address} (ok : valid h a) :
    read C h a = missing d C.cuts.u a.k a.i (rows a.panel) +
    if active h a then q d C.cuts.u (rows a.panel) -
      q d C.cuts.u ((rows a.panel).drop a.i) else 0 := by
  unfold read
  split
  · exact suffix_rule _ _ _
  · next hk => exact False.elim (hk ok.1)

theorem key_value (C : Run d p) {h : ℕ} (hh : 2 ≤ h) :
    read C h (key h) = h/2 - triple C.cuts := by
  rw [reading C (key_valid hh), anchor]
  simp [missing, active, key, rows, C.cuts.single, q, meet, triple]
  ring

theorem blind (C D : Run d p) {h : ℕ} {a : Address} (ok : valid h a) (ne : a ≠ key h) :
    read C h a = read D h a := by
  rw [reading C ok, reading D ok, anchor, anchor]
  have eq : missing d C.cuts.u a.k a.i (rows a.panel) =
      missing d D.cuts.u a.k a.i (rows a.panel) := by
    simp only [missing, C.cuts.single, D.cuts.single]
  rw [eq]
  split
  · next ha =>
      rw [shorter C.cuts D.cuts a.panel a.i
        (fun bad => ne ((address_iff h a).mp ⟨ha,bad⟩))]
  · rfl

structure Pair (d : Measure E) (p : ℝ) where
  A : Run d p
  B : Run d p
  chart : Split A.cuts

structure Baseline (d : Measure E) extends Pair d (1/2) where
  cmp : Comparison B.cuts (1/3) (1/18)

variable {h : ℕ} {a : Address}
theorem single_gap (S : Baseline d) (hh : 2 ≤ h) :
    read S.B h (key h) + 1/24 ≤ read S.A h (key h) := by
  rw [key_value _ hh, key_value _ hh, independent _ S.chart]
  linarith [parity _ S.cmp]

theorem single_iff (S : Baseline d) (hh : 2 ≤ h) (ok : valid h a) :
    read S.A h a ≠ read S.B h a ↔ a = key h := by
  constructor
  · exact fun ne => by_contra fun he => ne (blind S.A S.B ok he)
  · rintro rfl
    linarith [single_gap S hh]

def pool (S : Baseline d) (T : Pair d p) (ab moved : Bool) (h : ℕ) (a : Address) : ℝ :=
  if moved then
    if ab then read T.A h a + read S.B h a else read T.B h a + read S.A h a
  else
    if ab then read S.A h a + read S.B h a else read S.B h a + read S.A h a

theorem matched (T : Pair d p) (h : ℕ) (a : Address) :
    read T.A h a + read T.B h a = read T.B h a + read T.A h a := add_comm _ _

theorem pooled_bounds (S : Baseline d) (T : Pair d p) (hh : 2 ≤ h) :
    1/6 + p^3 ≤ h - pool S T true true h (key h) ∧
    h - pool S T true true h (key h) ≤ 1/4 + p^3 ∧
    1/8 ≤ h - pool S T false true h (key h) ∧
    h - pool S T false true h (key h) ≤ 1/8 + p^2 := by
  simp only [pool, ite_true, Bool.false_eq_true, ite_false, key_value _ hh,
    independent _ S.chart, independent _ T.chart]
  have nonneg : 0 ≤ triple T.B.cuts := d.positive _
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith [parity _ S.cmp, triple_upper S.B.cuts, triple_upper T.B.cuts]

theorem pooled_gap (S : Baseline d) (T : Pair d p) (hh : 2 ≤ h) :
    1/24 - p^2 + p^3 ≤ pool S T false true h (key h) - pool S T true true h (key h) := by
  obtain ⟨b,_,_,c⟩ := pooled_bounds S T hh
  linarith

theorem pooled_iff (S : Baseline d) (T : Pair d p) (hh : 2 ≤ h) (ok : valid h a)
    (gap : p^2 - p^3 < 1/24) (moved : Bool) :
    pool S T true moved h a ≠ pool S T false moved h a ↔ moved = true ∧ a = key h := by
  cases moved
  · simp [pool, add_comm]
  · by_cases e : a = key h
    · subst a
      simp only [and_self, iff_true]
      linarith [pooled_gap S T hh]
    · simp [e, pool, blind T.A T.B ok e, blind S.A S.B ok e]

theorem one_of_all (S : Baseline d) (T : Pair d (1/8)) (hh : 2 ≤ h) (ok : valid h a)
    (moved : Bool) :
    pool S T true moved h a ≠ pool S T false moved h a ↔ moved = true ∧ a = key h :=
  pooled_iff S T hh ok (by norm_num) moved

theorem robust (S : Baseline d) (T : Pair d (1/8)) (ab : Bool) (hh : 2 ≤ h)
    (z : ℝ) (err : |z - pool S T ab true h (key h)| < 43/3072) :
    ((h:ℝ) - z > 475/3072 ↔ ab = true) ∧ (h:ℝ) - z ≠ 475/3072 := by
  obtain ⟨low,_,_,high⟩ := pooled_bounds S T hh
  cases ab <;> simp only [abs_lt, Bool.false_eq_true, iff_false, iff_true] at * <;>
    constructor <;> linarith

end
end History
