module

public import CommonBounds.Samples

/-! # A stopping test using only the given diagonal samples and the current array -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Real

variable {k n : ℕ} {x y ε σ : ℝ} {q d : ℝ → ℝ} {A B : Sheet}

theorem GridUnder.extend {F : Sheet} (v : GridUnder k A B)
    (s : GridUnder k B F) : GridUnder k A F :=
  fun _ _ i j => (v i j).trans (s i j)

theorem rounds_top (p : 0 < k) (A : Sheet) (n : ℕ) : GridUnder k A (rounds k A n) := by
  induction n with
  | zero => exact fun _ _ _ _ => le_rfl
  | succ n v =>
    intro x y i j
    exact ((v i j).trans (sweep_top p _ i j)).trans
      (sweep_top p (transposeSheet (rowSweep k (rounds k A n))) j i)

theorem rounds_columns (p : 0 < k) (t : 0 < n) (A : Sheet) : GridRows k (transposeSheet (rounds k A n)) := by
  cases n with
  | zero => omega
  | succ s => exact sweep_rows p (transposeSheet (rowSweep k (rounds k A s)))

theorem Readings.extended (r : Readings k q d ε) (p : 0 < k)
    (u : GridUnder k (nodeTable k d) A) :
    Covers (BelowDiag (inputDiagonal q)) (addOffset (bilinear k A) (ε+1/(2*k))) := by
  intro F f x y i j
  have v := (r.grid_input f).interp p i j
  rw [bilin_offset p i j] at v
  have w := f.1.sample_gap p i j
  unfold addOffset at w ⊢
  linarith only [v,w,u.interp p i j]

theorem Readings.after_first_row (r : Readings k q d ε) (h : Tent q) (p : 0 < k) :
    Under (liftRows (rowSeed q)) (addOffset (bilinear k (rowSweep k (nodeTable k d))) (ε+1/(2*k))) := by
  have b := fun ⦃y⦄ (j : UnitPt y) =>
    ((sweep_rows p (nodeTable k d)).interp p j).offset (ε+1/(2*k))
  exact h.seed_copula.lift_under (h.seed_forced (r.extended p (sweep_top p _)) b) b

theorem Readings.finite_lower (r : Readings k q d ε) (h : Tent q) (p : 0 < k)
    (t : 0 < n) : Under (cycleSequence (rowSeed q) n)
      (addOffset (gridEstimate k n (nodeTable k d)) (ε+1/(2*k))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have base : Under (liftRows (cycleSequence (rowSeed q) n))
        (addOffset (bilinear k (rowSweep k (rounds k (nodeTable k d) n))) (ε+1/(2*k))) := by
      rcases n.eq_zero_or_pos with a|a
      · subst n
        exact r.after_first_row h p
      exact pass_lift p (h.seed_copula.stages n) (ih a)
    exact pass_flip (pass_lift p (h.seed_copula.stages n).lift.flip (pass_flip base))

theorem ceiling_rate (h : Tent q) (r : Readings k q d ε) (p : 0 < k) (t : 0 < n) :
    Under (gridEstimate k n (nodeTable k d)) (addOffset (commonBound q) (ε+1/(2*k))) ∧
    Under (commonBound q) (addOffset (gridEstimate k n (nodeTable k d)) (ε+1/(2*k)+3/(4*√n))) := by
  have s := both_offset (convex_ceiling h).1.bend (ε+1/(2*k))
  constructor
  · intro x y i j
    exact ((s.pass_upper (r.grid_output h p) n).interp p i j).trans (bilin_under p s i j)
  intro x y i j
  have l := r.finite_lower h p t i j
  have b := scale_rate h.seed_copula n t i j
  unfold addOffset at l b ⊢
  unfold commonBound
  linarith only [l,b]

theorem repair_sweep (p : 0 < k) (v : 0 ≤ σ) (w : GridRows k (transposeSheet A))
    (b : GridUnder k (rowSweep k A) (addOffset A σ)) :
    Separate 0 1 (bilinear k (withRepair k A σ)) := by
  apply grid_separate p
  · intro u j x y z i g t l a
    have c := sweep_rows p A j i g t l a
    have e := sweep_top p A i j
    have f := sweep_top p A t j
    have d := b g j
    have r := one_le_mul_of_one_le_of_one_le (i.gap p g l) (g.gap p t a)
    have m := mul_le_mul_of_nonneg_left r (mul_nonneg v (sub_nonneg.mpr (l.trans a).le))
    unfold addOffset at d
    unfold Chord at c
    unfold Chord withRepair repairWeight
    linarith only [m,c,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (l.trans a).le),
      mul_le_mul_of_nonneg_left e (sub_nonneg.mpr a.le),
      mul_le_mul_of_nonneg_left f (sub_nonneg.mpr l.le)]
  intro u j x y z i g t l a
  have c := w j i g t l a
  unfold Chord transposeSheet at c
  unfold Chord transposeSheet withRepair
  linarith only [c]

theorem ceiling_stop (h : Tent q) (r : Readings k q d ε) (p : 0 < k) (t : 0 < n)
    (v : 0 ≤ σ) (b : GridUnder k (rowSweep k (rounds k (nodeTable k d) n))
      (addOffset (rounds k (nodeTable k d) n) σ)) :
    Under (commonBound q) (addOffset (gridEstimate k n (nodeTable k d)) (ε+1/(2*k)+σ*(k:ℝ)^2/4)) := by
  let Z := rounds k (nodeTable k d) n
  have a := repair_sweep p v (rounds_columns p t (nodeTable k d)) b
  have w : GridUnder k Z (withRepair k Z σ) := fun _ _ i _ =>
    le_add_of_nonneg_right (mul_nonneg (by positivity) (bowl_limits i.1).1)
  have u : GridUnder k (withRepair k Z σ) (addOffset Z (σ*(k:ℝ)^2/4)) := by
    intro x y i _
    unfold withRepair addOffset
    linarith only [mul_le_mul_of_nonneg_left (bowl_limits i.1).2
      (show 0 ≤ σ*(k:ℝ)^2 by positivity)]
  have g := h.least_separate.2.2 (both_offset a _)
    (r.extended p ((rounds_top p (nodeTable k d) n).extend w))
  intro x y i j
  have z := g i j
  have e := u.interp p i j
  rw [bilin_offset p i j] at e
  change commonBound q x y ≤ bilinear k Z x y+_
  unfold addOffset at z
  unfold Z at *
  linarith only [z,e]

end CommonBounds
