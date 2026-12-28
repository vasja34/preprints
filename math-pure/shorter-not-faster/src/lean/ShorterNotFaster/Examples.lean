module

public import ShorterNotFaster
public import Mathlib.Tactic.NormNum

/-!
# Worked numerical witnesses (W1–W8)

Concrete kernel-checked instantiations of all four main theorem families:
* `example_cost_inversion` (W1)
* `example_depth_and_separation` (W2)
* `example_paired_churn` (W3)
* `example_width_three_bracket` (W4)
* `example_clock_support_blindness` (W5)
* `example_monotone_time_window` (W6)
* `example_ecm_collapse_and_schemmel` (W7)
* `example_compressed_code_and_walsh3d` (W8)
-/

@[expose] public section

namespace ShorterNotFaster

/-- Witness vector `[3, 1, 4, 1, 5, 9, 2, 6]` for the 8-point 3D Walsh–Hadamard Parseval split. -/
def sampleWalshVec : Fin 8 → ℤ
  | 0 => 3
  | 1 => 1
  | 2 => 4
  | 3 => 1
  | 4 => 5
  | 5 => 9
  | 6 => 2
  | 7 => 6

/-- W1: A 20% shorter route (`80 < 100`) is strictly slower (`1000 < 1040`) because per-start cost
rises by 30% (`13/10 > 100/80`); paired with the exact audited `fewer_faster + fewer_slower` sums. -/
theorem example_cost_inversion :
    (80 : ℝ) < 100 ∧ (100 : ℝ) * 10 < 80 * 13 ∧ (100 : ℝ) / 80 < 13 / 10 ∧
    (643 : ℕ) + 139 = 782 ∧ (259 : ℕ) + 121 = 380 ∧ (286 : ℕ) + 84 = 370 := by
  have hinv : (100 : ℝ) * 10 < 80 * 13 :=
    (shorter_is_slower (a := 100) (b := 80) (u := 10) (v := 13) (by norm_num) (by norm_num)).mpr
      (by norm_num)
  refine ⟨by norm_num, hinv, by norm_num, by decide, by decide, by decide⟩

/-- W2: Unique optimal probe depth `t = 4` for `a = 12, b = 3` (peak `1 / 144`), and
unimodular lattice slope separation on `(p, q) = (31, 61)` certifying `|p - q| > 29`. -/
theorem example_depth_and_separation :
    (4 : ℝ) / (12 + 3 * 4) ^ 2 = 1 / (4 * 12 * 3) ∧
    (∀ t : ℝ, 0 < t → t / (12 + 3 * t) ^ 2 ≤ 1 / (4 * 12 * 3)) ∧
    ¬ |(1 : ℝ) * 31 - 1 * 61| ≤ 29 := by
  refine ⟨(at_balance 12 3 4 (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num),
    fun t ht => optimal_depth 12 3 t (by norm_num) (by norm_num) ht, ?_⟩
  exact separated 2 1 1 1 31 61 1 29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- W3: Paired-total blindness on `n = 512` (`338` vs `338` hiding `236` flips, union `456`)
and on `n = 1024` (`569` vs `569` hiding `72` flips, union `605`). -/
theorem example_paired_churn :
    (118 : ℕ) = 118 ∧ 118 + 118 ≤ 2 * min 338 (512 - 338) ∧
    220 + 118 + 118 = 456 ∧
    (36 : ℕ) = 36 ∧ 36 + 36 ≤ 2 * min 569 (1024 - 569) ∧
    533 + 36 + 36 = 605 := by
  have h1 := paired_churn_bound 512 220 118 118 56 338 (by decide) (by decide) (by decide)
  have u1 := paired_union_excess 220 118 118 rfl
  have h2 := paired_churn_bound 1024 533 36 36 419 569 (by decide) (by decide) (by decide)
  have u2 := paired_union_excess 533 36 36 rfl
  exact ⟨h1.1, h1.2, u1, h2.1, h2.2, u2⟩

/-- W4: Sharp width-3 root bracket for `H = 100, a = 31, b = 47, z = 14`, confining
`w = x * y / 100 ∈ [14, 17)` to `{2, 3}` for `D = 5` and uniquely to `2` for `D = 7`. -/
theorem example_width_three_bracket (x y : ℝ)
    (hx1 : 31 ≤ x) (hx2 : x < 32) (hy1 : 47 ≤ y) (hy2 : y < 48) :
    (14 ≤ x * y / 100 ∧ x * y / 100 < 17) ∧
    (⌊(x * y / 100) / 5⌋ = 2 ∨ ⌊(x * y / 100) / 5⌋ = 3) ∧
    ⌊(x * y / 100) / 7⌋ = 2 := by
  have enc : (31 : ℝ) * 47 ≤ x * y ∧ x * y < 31 * 47 + 2 * 100 :=
    product_enclosure (by norm_num) (by norm_num) hx1 hy1 (by linarith) (by linarith)
      (by norm_num) (by linarith)
  have br : (14 : ℝ) ≤ x * y / 100 ∧ x * y / 100 < 14 + 3 :=
    width_three_bracket (by norm_num) enc (by norm_num) (by norm_num)
  have two : ⌊(x * y / 100) / 5⌋ = (2 : ℤ) ∨ ⌊(x * y / 100) / 5⌋ = (2 : ℤ) + 1 :=
    bucket_two_choices (q := 2) (z := 14) (r := 4) (D := 5) (w := x * y / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) br
  have one : ⌊(x * y / 100) / 7⌋ = (2 : ℤ) :=
    bucket_secure (q := 2) (z := 14) (r := 0) (D := 7) (w := x * y / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) br
  exact ⟨by constructor <;> linarith [br.1, br.2], by simpa using two, one⟩

/-- W5: Under 6-smooth clock ticks (`D = 6`), cyclic order `12 * 5 = 60` returns from `x = 15`
but never from `x = 16`, while unsupported orders `5` and `7` share identical all-false profiles. -/
theorem example_clock_support_blindness :
    (∃ t, Admitted 6 t ∧ 12 * 5 ∣ t * 15) ∧
    (¬ ∃ t, Admitted 6 t ∧ 12 * 5 ∣ t * 16) ∧
    returnProfile 6 5 = returnProfile 6 7 := by
  have hs : Admitted 6 12 := ⟨2, by decide⟩
  have h5 : Nat.gcd 5 6 = 1 := by decide
  have h7 : Nat.gcd 7 6 = 1 := by decide
  have ret15 : ∃ t, Admitted 6 t ∧ 12 * 5 ∣ t * 15 :=
    (returns_iff hs h5).mpr (by decide)
  have ret16 : ¬ ∃ t, Admitted 6 t ∧ 12 * 5 ∣ t * 16 := by
    rw [returns_iff hs h5]
    decide
  have unsup5 : ¬ Supported 6 5 := fun ⟨k, hk⟩ => by
    have h1 := identity_only h5 ⟨k, hk⟩ (Nat.dvd_refl 5)
    omega
  have unsup7 : ¬ Supported 6 7 := fun ⟨k, hk⟩ => by
    have h1 := identity_only h7 ⟨k, hk⟩ (Nat.dvd_refl 7)
    omega
  exact ⟨ret15, ret16, profile_classification.mpr (Or.inr ⟨unsup5, unsup7⟩)⟩

/-- W6: On horizon `L = 7` with cuts `a = 2, b = 5`, the hit window is `[2, 5)`, and directed
scanning hits `2` from `k = 0` (`00 -> up`) and `4` from `k = 7` (`11 -> down`). -/
theorem example_monotone_time_window :
    (∀ j, j ≤ 7 → (windowHit (step 2) (step 5) j = true ↔ 2 ≤ j ∧ j < 5)) ∧
    ((visits 7 0 (step 2) (step 5)).find? (windowHit (step 2) (step 5)) = some 2) ∧
    ((visits 7 7 (step 2) (step 5)).find? (windowHit (step 2) (step 5)) = some 4) := by
  refine ⟨fun j _ => by simpa using window_between 2 5 j, by decide, by decide⟩

/-- W7: Exact 84-bit semiprime factorization, projective `xadd` collapse and persistence,
Schemmel count and uniform curvature on `N = 77 = 7 * 11`, and band saturation in `ZMod 7 × ZMod 11`. -/
theorem example_ecm_collapse_and_schemmel :
    (3497844512629 : ℕ) * 3302737771393 = 11552463190319537703422197 ∧
    xadd (3 : ℤ) 5 6 10 11 0 = (0, 0) ∧
    xadd (0 : ℤ) 0 17 29 31 37 = (0, 0) ∧
    schemmelCount (7 : ℤ) 11 6 = 5 ∧
    schemmelCount (7 : ℤ) 11 5 - 2 * schemmelCount (7 : ℤ) 11 6 + schemmelCount (7 : ℤ) 11 7 = 2 ∧
    ((0 : ZMod 7) * (4 : ZMod 7), (3 : ZMod 11) * (0 : ZMod 11)) = (0, 0) := by
  have h3 : (3 : ZMod 11) ≠ 0 := by decide
  have h4 : (4 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcol : xadd (3 : ℤ) 5 6 10 11 0 = (0, 0) := collapsed_o 3 5 6 10 11 (by norm_num)
  have hper : xadd (0 : ℤ) 0 17 29 31 37 = (0, 0) := xadd_persists 17 29 31 37
  have hbm := block_memory (K := ZMod 7) (L := ZMod 11) ((0 : ZMod 7), (3 : ZMod 11))
    ((4 : ZMod 7), (0 : ZMod 11)) rfl rfl h3 h4
  exact ⟨by decide, hcol, hper, schemmel_edge (7 : ℤ) 11, schemmel_curvature (7 : ℤ) 11 6, hbm.1⟩

/-- W8: Compressed Frobenius power/sum identities on `ZMod (7 * 11)`, non-unit mask loss on
`35 = 5 * 7`, and exact 8-point 3D Walsh–Hadamard Parseval split `8 * 173 = 31^2 + 423 = 1384`. -/
theorem example_compressed_code_and_walsh3d :
    (2 : ZMod (7 * 11)) ^ (7 * 11 + 1) = (2 : ZMod (7 * 11)) ^ (7 + 11) ∧
    (2 : ZMod (7 * 11)) ^ (7 * 11) + 2 = (2 : ZMod (7 * 11)) ^ 7 + (2 : ZMod (7 * 11)) ^ 11 ∧
    (35 : ℤ) - 1 - (5 - 1) * (7 - 1) = 10 ∧
    (∑ i : Fin 8, (sampleWalshVec i) ^ 2 = 173) ∧
    walsh3d sampleWalshVec 0 = 31 ∧
    (∑ r : Fin 7, (walsh3d sampleWalshVec r.succ) ^ 2 = 423) ∧
    8 * (173 : ℤ) = 31 ^ 2 + 423 ∧
    (∀ i : Fin 8, walsh3d (walsh3d sampleWalshVec) i = 8 * sampleWalshVec i) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcop : Nat.Coprime 7 11 := by decide
  have hpow := compressed_power hcop (2 : ZMod (7 * 11))
  have hsum := compressed_sum hcop (2 : ZMod (7 * 11))
  have hloss : (35 : ℤ) - 1 - (5 - 1) * (7 - 1) = 10 := by
    have := unit_loss (5 : ℤ) 7 35 (by norm_num)
    linarith
  have hpar := walsh3d_parseval sampleWalshVec
  have hsq : ∑ i : Fin 8, (sampleWalshVec i) ^ 2 = 173 := by decide
  have hdc : walsh3d sampleWalshVec 0 = 31 := by decide
  have hac : ∑ r : Fin 7, (walsh3d sampleWalshVec r.succ) ^ 2 = 423 := by decide
  exact ⟨hpow, hsum, hloss, hsq, hdc, hac, by linarith, walsh3d_involution sampleWalshVec⟩

end ShorterNotFaster
