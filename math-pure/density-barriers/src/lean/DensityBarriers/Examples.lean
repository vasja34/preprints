module
public import DensityBarriers.Elimination
public import DensityBarriers.Sector
public import DensityBarriers.Layers
public import DensityBarriers.Shell
public import DensityBarriers.Clock
public import DensityBarriers.Meet
public import DensityBarriers.Haar
public import DensityBarriers.MapRank

@[expose] public section
namespace DensityBarriers

/-- Concrete `q`-elimination witness for `N = 35 = 5 * 7`, `u = 1, v = 1`, neighbor `F(N) = N - 1 = 34`, `m = 2`. -/
theorem example_eliminate_neighbor :
    (2 : ℤ) ∣ 1 * 5 - 1 * 7 ∧ (2 : ℤ) ∣ ev (5 * 7) [-1, 1] ∧ (2 : ℤ) ∣ hom (1 * 5 * 5) 1 [-1, 1] := by
  refine ⟨by decide, by decide, ?_⟩
  exact eliminate 2 5 7 1 1 [-1, 1] (by decide) (by decide)

/-- Concrete short-cofactor certificate: `p = 5, q = 7, u = 1, v = 1, m = 2, r = -1`. -/
theorem example_short_cofactor :
    ((-1 : ℤ)) ^ 2 ≤ 16 * 1 * 1 * 5 := by
  exact short_cofactor 5 7 1 1 12 11 2 1 1 5 (-1)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)

/-- Concrete public-exponent clock witness at `N = 77 = 7 * 11`: `H = 9, J = 0, C = 30`, `localClock 77 = 6`, `2^30 ≡ 2^0 [MOD 77]`. -/
theorem example_clock_seventyseven :
    2 ^ 30 ≡ 2 ^ 0 [MOD 77] ∧ localClock 77 = 6 ∧ 6 ∣ (30 - 0) := by
  decide

/-- Concrete external order-hit witness: `p = 11353, q = 14753, x = 15819` gives `p + q - 2*x = -5532 = -3 * 1844`, dividing `14753 - 1`, and `2^1844 ≡ 1 [MOD 14753]`. -/
theorem example_external_order_hit :
    (11353 : ℤ) + 14753 - 2 * 15819 = -5532 ∧
    (1844 : ℤ) ∣ (-5532 : ℤ) ∧
    (1844 : ℕ) ∣ (14753 - 1) ∧
    2 ^ 1844 ≡ 1 [MOD 14753] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h16 : 2 ^ 16 ≡ 6524 [MOD 14753] := by decide
  have h64 : 2 ^ 64 ≡ 14488 [MOD 14753] := by
    calc 2 ^ 64 = (2 ^ 16) ^ 4 := by rw [← pow_mul]
      _ ≡ 6524 ^ 4 [MOD 14753] := h16.pow 4
      _ ≡ 14488 [MOD 14753] := by decide
  have h256 : 2 ^ 256 ≡ 6303 [MOD 14753] := by
    calc 2 ^ 256 = (2 ^ 64) ^ 4 := by rw [← pow_mul]
      _ ≡ 14488 ^ 4 [MOD 14753] := h64.pow 4
      _ ≡ 6303 [MOD 14753] := by decide
  have h1792 : 2 ^ 1792 ≡ 8725 [MOD 14753] := by
    calc 2 ^ 1792 = (2 ^ 256) ^ 7 := by rw [← pow_mul]
      _ ≡ 6303 ^ 7 [MOD 14753] := h256.pow 7
      _ ≡ 8725 [MOD 14753] := by decide
  have h52 : 2 ^ 52 ≡ 13287 [MOD 14753] := by decide
  calc 2 ^ 1844 = 2 ^ 1792 * 2 ^ 52 := by rw [← pow_add]
    _ ≡ 8725 * 13287 [MOD 14753] := h1792.mul h52
    _ ≡ 1 [MOD 14753] := by decide

/-- Concrete Jacobi spectral-mass witness: for `N = 539 = 7^2 * 11`, squarefree part `u = 11`, frequency `49` gives `gcd(49, 539) = 49`, and `B_539 = 10*(36/539)^2 + 60*(1/539)^2 = 13020/290521` lies in `[1/(11*(1+10)^4), 1/11]`. -/
theorem example_jacobi_spectral_mass :
    539 = 7 ^ 2 * 11 ∧
    Nat.gcd 49 539 = 49 ∧
    10 * ((36 : ℚ) / 539) ^ 2 + 60 * ((1 : ℚ) / 539) ^ 2 = 13020 / 290521 ∧
    (1 : ℚ) / (11 * (1 + 10) ^ 4) ≤ 13020 / 290521 ∧
    (13020 : ℚ) / 290521 ≤ 1 / 11 := by
  norm_num

/-- Concrete rank-6 cubic-quadratic torus split witness: `N = 118515151 = 10357 * 11443` and `gcd(N, 96071532) = 10357`. -/
theorem example_torus_split :
    118515151 = 10357 * 11443 ∧
    Nat.gcd 118515151 96071532 = 10357 ∧
    Nat.gcd 118515151 54053183 = 10357 ∧
    Nat.gcd 118515151 41966564 = 10357 := by decide

/-- Concrete shell widths (`0 -> 1, 1 -> 3, 2 -> 5`) and two-table CRT witness (`u = 15, v = 11, L = 165, s = 100, a = 5, b = 3, k = 1`). -/
theorem example_shell_and_carry :
    (0 + 1) ^ 2 = 0 ^ 2 + 1 ∧
    (1 + 1) ^ 2 = 1 ^ 2 + 3 ∧
    (2 + 1) ^ 2 = 2 ^ 2 + 5 ∧
    100 + 165 = 5 * 11 + 3 * 15 + 1 * 165 := by decide

/-- Concrete Haar resolution flatness and uniform-half TV witness on the 6-periodic indicator `(1, 0, 1, 0, 0, 0)` at `h = 31` (`k = 5, r = 1`): `L = 11, R = 10`, `|L - R|/(L + R) = 1/21 ≤ 1/10`, and `TV = 1/31`. -/
theorem example_haar_ratio_flat :
    let W : ℕ → ℕ := fun i => if i % 6 == 0 || i % 6 == 2 then 1 else 0
    segSum W 0 31 = 11 ∧
    segSum W 31 31 = 10 ∧
    |((segSum W 0 31 : ℚ) - (segSum W 31 31 : ℚ))| / ((segSum W 0 31 : ℚ) + (segSum W 31 31 : ℚ)) ≤ 1 / (2 * 5) ∧
    (((∑ x ∈ Finset.range 6,
      Int.natAbs ((if x < 31 % 6 then (1 : ℤ) else 0) -
                  (if (x + 6 - 31 % 6) % 6 < 31 % 6 then (1 : ℤ) else 0))) : ℕ) : ℚ) / (2 * (31 : ℚ)) = 1 / 31 := by
  intro W
  have hL : segSum W 0 31 = 11 := by decide
  have hR : segSum W 31 31 = 10 := by decide
  have hper : ∀ j, W (j + 6) = W j := fun j => by
    simp only [W, Nat.add_mod_right]
  have hbound := haar_ratio_bound W 6 0 31 31 (by decide) hper (by decide) (by decide)
  have htv := uniform_half_tv 6 31 (by decide) (by decide)
  refine ⟨hL, hR, ?_, ?_⟩
  · dsimp only at hbound
    rwa [show ((31 / 6 : ℕ) : ℚ) = 5 by norm_num] at hbound
  · dsimp only at htv
    rw [Nat.cast_ofNat] at htv
    rw [htv]
    norm_num

/-- Concrete mod-64 disjoint-phase witness: `w1 = 1` and `w2 = 9` share `w ≡ 1 [MOD 4]` and row density 4, yet their admissible sets `{2, 18, 46, 62}` and `{6, 10, 54, 58}` are disjoint. -/
theorem example_mod64_disjoint_residues :
    mod64RowCount 1 = 4 ∧
    mod64RowCount 9 = 4 ∧
    (∀ s : Fin 64, ¬ (mod64Bit 1 s.val && mod64Bit 9 s.val)) := by decide

/-- Concrete modulo-`N^2` erasure witness: `2 ≡ 17 [MOD 15]` implies `2^15 ≡ 17^15 [MOD 225]`. -/
theorem example_lift_erases_mod_n2 :
    2 ^ 15 ≡ 17 ^ 15 [MOD 15 * 15] := by
  exact lift 2 17 14 (by decide)

end DensityBarriers
