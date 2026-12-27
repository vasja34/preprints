module
public import TwoBeacons.DivisorSphere
public import TwoBeacons.Channels
public import TwoBeacons.Harmonics
public import TwoBeacons.Beacons
public import TwoBeacons.FactorPaths
public import TwoBeacons.OptimalRoute

@[expose] public section
namespace TwoBeacons

/-!
# Concrete Kernel-Checked Witnesses (`TwoBeacons.All`)

Ten finite numerical witnesses across all five pillars, verified directly by
the Lean kernel without external axioms or native evaluation.
-/

/-- Divisor-sphere witness on `N = 77 = 7 * 11`: `7` and `11` pass the threshold test,
while non-divisor `14` has `gcd(14, 77) = 7` and satisfies `2 * gcd(14, 77) ≤ 14`. -/
theorem example_divisor_sphere_seventyseven :
    7 < 2 * Nat.gcd 7 77 ∧
    11 < 2 * Nat.gcd 11 77 ∧
    ¬ 14 ∣ 77 ∧
    2 * Nat.gcd 14 77 ≤ 14 ∧
    Nat.gcd (Nat.gcd 14 77) 77 = 7 := by
  refine ⟨(threshold 77 7 (by decide)).mpr (by decide),
    (threshold 77 11 (by decide)).mpr (by decide),
    by decide, miss 77 14 (by decide) (by decide), ?_⟩
  rw [projection]
  decide

/-- Orthogonal-channel, conic, and variance witness on `N = 77 = 7 * 11`:
`T(1) = 60`, `T(2) = 72`, `C_U(1) = -11`, `C_V(1) = -7`, and `Var(Ξ) = 4114`. -/
theorem example_channels_seventyseven :
    ((7 : ℤ) - 1) * (11 - 1) = 60 ∧
    ((7 : ℤ) - 1) * (11 + 1) = 72 ∧
    ((77 : ℤ) - 1 + 7 - 11) = 72 ∧
    (77 : ℤ) ^ 2 - 2 * 77 * 11 - 11 ^ 2 = 4114 ∧
    (77 : ℤ) ^ 2 - 2 * 77 * 7 - 7 ^ 2 = 4802 := by
  decide

/-- Harmonic-pair and cubic-energy witness: on `N = 77, c = 2` (`λ_7 = 1, λ_11 = -1`),
`E_2 = 231, E_1 = 253, Δ = -22` decodes `r = 7`; on `N = 8137`, `|cos α| = 199/10000`
forces `|2*(199/10000)^2 - 1| ≥ 1/2`. -/
theorem example_harmonic_pair_and_cubic :
    (2 * (7 : ℤ) - 1 - 2 * 1) * (2 * 11 - 1) = 231 ∧
    (2 * (7 : ℤ) - 1 - 2 * 1) * (2 * 11 - 1 - 2 * (-1)) = 253 ∧
    (-1 : ℤ) * (231 - 253) + 2 + 4 * 1 = 4 * 7 ∧
    (1 : ℝ) / 2 ≤ |2 * ((199 : ℝ) / 10000) ^ 2 - 1| := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h := two_modes ((199 : ℝ) / 10000)
  rcases h with h1 | h2
  · exfalso
    norm_num at h1
  · exact h2

/-- Headline two-beacon witness on `N = 8137 = 79 * 103`, `c = 5`:
earliest beacons `u = 20, v = 59` satisfy `A(1) = -2`, `A(2) = -154`,
`gcd((-2)^2 - 64*5, 8137) = 79`, and `|-2| - (-154)/2 = 79`. -/
theorem example_two_beacons_landmark :
    8137 = 79 * 103 ∧
    (20 : ℤ) + 59 = 79 ∧
    (20 : ℤ) ^ 2 - 5 = 79 * 5 ∧
    2 * ((59 : ℤ) - 3 * 20) = -2 ∧
    2 * |(-2 : ℤ)| - 2 * 79 = -154 ∧
    Nat.gcd 316 8137 = 79 ∧
    Int.natAbs (-2 : ℤ) + 77 = 79 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  rw [sample 20 59 79 (by decide)]
  decide

/-- Opposite-branch Bernoulli kernel witness on `N = 8137 = 79 * 103`, `c = 5`, `u = 20`:
`S_2 = 2 * 103 * K_79^(2)(20) = -172834` recovers the opposite prime `gcd(172834, 8137) = 103`. -/
theorem example_quadratic_kernel_landmark :
    2 * (103 : ℤ) * quadKernel 79 20 = -172834 ∧
    Nat.gcd 172834 8137 = 103 ∧
    2 * (103 : ℤ) * quadKernel 79 20 - 12 * 103 * 5 = 8137 * (-22) := by
  refine ⟨by decide, by decide, ?_⟩
  have h := quadratic_code 79 20 103 5 5 (by decide)
  exact h

/-- Coordinate-free quadratic-ring idempotent witness on `N = 8137 = 79 * 103`:
`e = 2370 = 30 * 79 = 23 * 103 + 1` satisfies `e^2 ≡ e (mod 8137)`,
`gcd(2370, 8137) = 79`, and `gcd(2369, 8137) = 103`. -/
theorem example_idempotent_landmark :
    (2370 : ℤ) = 79 * 30 ∧
    (2370 : ℤ) - 1 = 103 * 23 ∧
    (2370 : ℤ) ^ 2 - 2370 = 8137 * 690 ∧
    Nat.gcd 2370 8137 = 79 ∧
    Nat.gcd 2369 8137 = 103 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  exact idempotent 79 103 2370 30 23 (by decide) (by decide)

/-- Smooth-order chain necessity counterexamples:
at `B = 3` (`D_3 = 3`), `N = 221 = 17 * 13, c = 67` splits despite `v_2(16) = 4 > 2 = v_2(12)`,
and `N = 589 = 31 * 19, c = 160` splits despite `15 ∤ 3` and `9 ∤ 3`. -/
theorem example_smooth_chain_counterexamples :
    221 = 17 * 13 ∧
    67 ^ 6 % 17 = 1 ∧
    67 ^ 6 % 13 = 12 ∧
    589 = 31 * 19 ∧
    160 ^ 3 % 31 = 1 ∧
    160 ^ 3 % 19 = 18 := by
  decide

/-- Optimal route cost and divisor-free decoder witness on `N = 539 = 11 * 7^2`:
`M(539) = 184877`, and `unpack 539 (184877^2) = [(11, 1), (49, 2)]`. -/
theorem example_optimal_route_compact :
    Route.score [11, 7, 7] = 184877 ∧
    Route.unpack 539 (184877 ^ 2) = [(11, 1), (49, 2)] ∧
    Route.score [11, 7, 7] < Route.score [7, 11, 7] ∧
    Route.score [11, 7, 7] < Route.score [7, 7, 11] := by
  decide

/-- Additional optimal-route decoder witnesses on `N = 847 = 11^2 * 7`, `N = 49 = 7^2`, and `N = 1`. -/
theorem example_optimal_route_powers :
    Route.score [11, 11, 7] = 456533 ∧
    Route.unpack 847 (456533 ^ 2) = [(121, 2), (7, 1)] ∧
    Route.unpack 49 (343 ^ 2) = [(49, 2)] ∧
    Route.unpack 1 1 = [] := by
  decide

/-- 1-bit optimal toll witness on `N = 539 = 11 * 7^2`:
the sharp transition occurs at `τ = 539 / 11 = 49` (`work = 1` vs `work = 2` at `τ = 48`). -/
theorem example_one_bit_toll_transition :
    Route.work (Route.toll 49) [11, 7, 7] = 1 ∧
    Route.work (Route.toll 48) [11, 7, 7] = 2 ∧
    Route.work (Route.toll 49) [7, 11, 7] = 2 ∧
    Route.work (Route.toll 49) [7, 7, 11] = 2 := by
  decide

end TwoBeacons
