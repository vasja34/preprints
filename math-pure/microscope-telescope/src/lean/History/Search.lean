module

public import History.Law
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! A single exceptional channel among identical copies. Queries are
common addresses and arbitrary binary masks. -/
namespace History
noncomputable section
variable {E : Type} [Lattice E] [OrderTop E] {d : Measure E}
variable {p : ℝ} (S : Baseline d) (T : Pair d p) {n m h : ℕ}

structure Query (n h : ℕ) where
  address : Address
  ok : valid h address
  mask : Fin n → Bool

def slot (h : ℕ) (a : Address) (raised paritySite : Bool) :=
  if raised then if paritySite then read T.B h a else read T.A h a
  else if paritySite then read S.B h a else read S.A h a

def reference (q : Query n h) : ℝ :=
  ∑ i, slot S T h q.address (q.mask i) false

def response (q : Query n h) (b : Fin n) : ℝ :=
  ∑ i, if i = b then slot S T h q.address (q.mask i) true
       else slot S T h q.address (q.mask i) false

theorem residual (q : Query n h) (b : Fin n) :
    reference S T q - response S T q b =
    slot S T h q.address (q.mask b) false - slot S T h q.address (q.mask b) true := by
  unfold reference response
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ ne; simp [ne]
  · simp

theorem same_bit (q : Query n h) (x y : Fin n) (same : q.mask x = q.mask y) :
    response S T q x = response S T q y := by
  have h1 := residual S T q x
  rw [same] at h1
  linarith [residual S T q y]

theorem no_signal (q : Query n h) (off : q.address ≠ key h) (b : Fin n) :
    response S T q b = reference S T q := by
  have t := residual S T q b
  simp [slot, blind S.A S.B q.ok off, blind T.A T.B q.ok off] at t
  exact (sub_eq_zero.mp t).symm

def test (hh : 2 ≤ h) (mask : Fin n → Bool) : Query n h := ⟨key h,key_valid hh,mask⟩

def maskMiddle (p : ℝ) := (1/24 + residualCap p)/2

theorem membership (hh : 2 ≤ h) (mask : Fin n → Bool) (b : Fin n) (z : ℝ)
    (err : |z - response S T (test hh mask) b| < (1/24 - residualCap p)/2) :
    (reference S T (test hh mask) - z < maskMiddle p ↔ mask b = true) ∧
    reference S T (test hh mask) - z ≠ maskMiddle p := by
  have t := residual S T (test hh mask) b
  change _ = slot S T h (key h) (mask b) false - slot S T h (key h) (mask b) true at t
  rw [abs_lt] at err
  unfold maskMiddle residualCap at *
  cases e : mask b <;> simp only [e, slot, Bool.false_eq_true, ite_false, ite_true,
    iff_true, iff_false, key_value _ hh, independent _ T.chart, independent _ S.chart] at t ⊢
  · constructor <;> linarith [parity S.B.cuts S.cmp]
  · constructor <;> linarith [triple_upper T.B.cuts]

/-- The all-A reference is computable from a count, with no unknown ranks. -/
theorem reference_count (hh : 2 ≤ h) (mask : Fin n → Bool) :
    let r : ℝ := (Finset.univ.filter (fun i => mask i = true)).card
    reference S T (test hh mask) = r * ((h:ℝ)/2 - p^3) +
      (n - r) * ((h:ℝ)/2 - 1/8) := by
  have eq : reference S T (test hh mask) =
      ∑ i, ((if mask i = true then (1:ℝ)/8 - p^3 else 0) + ((h:ℝ)/2 - 1/8)) := by
    apply Finset.sum_congr rfl
    intro i _
    cases e : mask i <;> simp [test, slot, e, key_value _ hh, independent _ S.chart,
      independent _ T.chart]
    ring
  rw [eq, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

/-- All error vectors in the open box return the unique correct codeword. -/
theorem noisy_schedule (p : ℝ) (hh : 2 ≤ h) (bound : n ≤ 2^m) :
    ∃ code : Fin n ↪ (Fin m → Bool), ∀ (S : Baseline d) (T : Pair d p)
      (b : Fin n) (z : Fin m → ℝ),
      (∀ t, |z t - response S T (test hh (fun x => code x t)) b| < (1/24 - residualCap p)/2) →
      (∀ t, reference S T (test hh (fun x => code x t)) - z t ≠ maskMiddle p) ∧
      (∀ x, (∀ t, (reference S T (test hh (fun j => code j t)) - z t < maskMiddle p
        ↔ code x t = true)) ↔ x = b) := by
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin m → Bool) := by
    simpa [Fintype.card_fun] using bound
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨code, ?_⟩
  intro S T b z err
  have bit (t : Fin m) := membership S T hh (fun x => code x t) b (z t) (err t)
  refine ⟨fun t => (bit t).2, ?_⟩
  intro x
  constructor
  · intro good
    apply code.injective
    funext t
    exact Bool.eq_iff_iff.mpr ((good t).symm.trans (bit t).1)
  · rintro rfl t
    exact (bit t).1

def trace (plan : Fin n → Fin m → Query n h) (b : Fin n) (t : Fin m) :=
  response S T (plan b t) b

/-- A deterministic adaptive history table. On any two worlds with equal
earlier answers the next operation has to be identical. -/
def causal (plan : Fin n → Fin m → Query n h) : Prop :=
  ∀ b c t, (∀ s, s < t → trace S T plan b s = trace S T plan c s) → plan b t = plan c t

theorem budget_lower (plan : Fin n → Fin m → Query n h) (ok : causal S T plan)
    (solves : Function.Injective (trace S T plan)) : n ≤ 2^m := by
  let bits := fun (b : Fin n) (t : Fin m) => (plan b t).mask b
  have inj : Function.Injective bits := by
    intro b c eq
    apply solves
    funext t
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      have q := ok b c t ih
      have same : (plan b t).mask b = (plan c t).mask c := congrFun eq t
      unfold trace
      rw [q] at same ⊢
      exact same_bit S T _ b c same
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective bits inj

theorem budget_iff (hh : 2 ≤ h) (gap : residualCap p < 1/24) :
    (∃ plan : Fin n → Fin m → Query n h, causal S T plan ∧
      Function.Injective (trace S T plan)) ↔ n ≤ 2^m := by
  constructor
  · rintro ⟨plan,ok,solves⟩
    exact budget_lower S T plan ok solves
  · intro bound
    have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin m → Bool) := by
      simpa [Fintype.card_fun] using bound
    obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hcard
    let q := fun t : Fin m => test hh (fun b => code b t)
    refine ⟨fun _ t => q t, fun _ _ _ _ => rfl, ?_⟩
    intro b c eq
    apply code.injective
    funext t
    have same : response S T (q t) b = response S T (q t) c := congrFun eq t
    have mem (x : Fin n) : reference S T (q t) - response S T (q t) x < maskMiddle p ↔
        code x t = true := (membership S T hh _ x _ (by simp [q]; linarith)).1
    have mb := mem b
    rw [same, mem c] at mb
    exact Bool.eq_iff_iff.mpr mb.symm

theorem mask_tolerance : maskMiddle (1/8) = 85/3072 ∧
    (1/24 - residualCap (1/8))/2 = 43/3072 := by
  norm_num [maskMiddle, residualCap]

end
end History
