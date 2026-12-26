module
public import SmithLayers.ExtraData
public import SmithLayers.FullInput
public import SmithLayers.Powers
public import SmithLayers.KernelMaximum

@[expose] public section
noncomputable section

open SmithLayers SmithLayers.Weighted SmithLayers.Measure SmithLayers.Local
open ArithmeticProofFramework

namespace SmithLayers.Affine

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  (unif : Irreducible (Extra.three.val : R))

-- Recover the sharp observation boundary using the actual local divided-image rank.
theorem leading_sum (a n : ℕ) :
    (∑ i, min n (padicValInt Extra.three.val (Extra.long a i))) = min n (a+2) := by
  have h := Extra.scaled_spectrum a n
  have z := missing (Extra.enlarged 1 a)
  rw [(Extra.at_three 1 a).1, (Weighted.shape 4 Unit).2, Fintype.card_unit] at z
  have c : Weighted.levels 4 + (2 * (4 + 1)).choose (4 + 1) + 2 + 1 = 640 := by decide
  rw [c] at z
  have zz : zeros (Extra.long a) = 42 := by omega
  rw [spectrum_zero,zz] at h
  exact Nat.add_left_cancel h

def reading (a i : ℕ) :=
  (meter unif (Rows 4)).readAt (Local.span R (cut 4 (Extra.affine 1 a))) i

include unif
theorem threshold (a i : ℕ) :
    reading R unif a i = if i < a+2 then 597 else 598 := by
  let A := cut 4 (Extra.affine 1 a)
  let X := sp R (Local.span ℚ A)
  let Y := Local.span R A
  let m := meter unif (Rows 4)
  have cover : Y ≤ X := by
    have t := Local.included R A ⊤ (Local.span ℚ A) (by rw [Submodule.map_top]; exact le_rfl)
    rw [inputImage,Local.sp_top,Submodule.map_top] at t
    exact t
  have f (n : ℕ) : m.thick X Y n = min n (a+2) := by
    have g := local_depth R Extra.three unif (Extra.enlarged 1 a) n
    rw [Local.finite_record unif,leading_sum] at g
    exact_mod_cast g
  have up : m.readAt X i = 598 := by
    rw [show m.readAt X i = _ from Local.stationary R Extra.three unif (Local.span ℚ A) i]
    rw [Local.span,Local.linear,Matrix.finrank_range_mulVecLin]
    exact (Extra.at_three 1 a).1
  have bd : m.readAt Y i ≤ 598 := (m.ordered (m.mono.iterate i cover)).trans_eq up
  have step : m.thick X Y (i+1) = m.thick X Y i + (598 - m.readAt Y i) := by
    rw [m.prefix_exact,Finset.sum_range_succ,← m.prefix_exact,Meter.gap,sup_eq_left.mpr cover,up]
  rw [f,f] at step
  change m.readAt Y i = _
  split <;> omega

theorem separate (a b : ℕ) (lt : a < b) :
    (∀ i < a+2, reading R unif a i = reading R unif b i) ∧
    reading R unif a (a+2) = 598 ∧ reading R unif b (a+2) = 597 ∧
    (∀ k < a+3, logged Extra.three (cut 4 (Extra.affine 1 a)) k =
      logged Extra.three (cut 4 (Extra.affine 1 b)) k) ∧
    logged Extra.three (cut 4 (Extra.affine 1 a)) (a+3) ≠
      logged Extra.three (cut 4 (Extra.affine 1 b)) (a+3) := by
  have r (x k : ℕ) : logged Extra.three (cut 4 (Extra.affine 1 x)) k = 42*k+min k (x+2) :=
    (logged_eq _ _ (Extra.enlarged 1 x)).trans (Extra.scaled_spectrum x k)
  refine ⟨fun i hi => ?_, ?_, ?_, fun k hk => ?_, ?_⟩ <;>
  simp only [threshold,r] <;>
  (try split_ifs) <;> omega

end SmithLayers.Affine
