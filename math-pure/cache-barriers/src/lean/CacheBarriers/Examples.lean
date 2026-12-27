module

public import CacheBarriers
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Machine-Checked Finite Witnesses for Cache Barriers

Certifies all eight primary worked witnesses (W1–W8) inside the Lean kernel:
- W1: `N = 85` binomial rebound at `k = 10` vs. monotone GCD `gcdPrefix 85 10 = 17`.
- W2: `N = 77, k = 3` shift matrix `M_{i,j}` (`4 × 4` upper-triangular) and `O(1)` sliding counter.
- W3: Kempner threshold `d(65536) = 18` and cycle edge-union recurrence `U_79 = 19746989890722951446`.
- W4: `N = 114189877 = 10007 * 11411` (`b = 27`), all `756` corridor cells empty.
- W5: `N = 1891 = 31 * 61` corridor hit, multiplicative clock `C = 902, J = 2`, and norm-1 phase `d = -1`.
- W6: `N = 3569 = 43 * 83, d = 3` four trace peaks `{20, 636, 1168, 1784}` mod `1804` vs. unique algebra hit.
- W7: `N = 183641 = 409 * 449` and `N = 2993 = 41 * 73` Steinfeld-Zheng vs. unshifted squaring separation.
- W8: Montgomery curve `10y^2 = x^3 + x`, `P = (2, 1)`, `ℓ = 11`: `5P + 2P` gives content `2` vs. `6P + P` content `0`.
-/

namespace CacheBarriers

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- W1: On `N = 85 = 5 * 17`, `C(85 + 10, 10) ≡ 1 [MOD 85]` rebounds silently at `k = 2p_* = 10`,
    whereas the monotone GCD prefix drops at `k = 5` and stays at `17`. -/
theorem example_monotone_rebound :
    (85 + 10).choose 10 % 85 = 1 ∧
    gcdPrefix 85 4 = 85 ∧
    gcdPrefix 85 5 = 17 ∧
    gcdPrefix 85 10 = 17 ∧
    gcdPrefix 85 17 = 1 := by
  decide

private theorem min_fac_seventy_seven : (77 : ℕ).minFac = 7 := by
  have hle : (77 : ℕ).minFac ≤ 7 := Nat.minFac_le_of_dvd (by decide) (by decide)
  have hpr : (77 : ℕ).minFac.Prime := Nat.minFac_prime (by decide)
  have hdvd : (77 : ℕ).minFac ∣ 77 := Nat.minFac_dvd 77
  have hge : 2 ≤ (77 : ℕ).minFac := hpr.two_le
  interval_cases h : (77 : ℕ).minFac <;> simp_all

/-- W2: On `N = 77 = 7 * 11` with `k = 3` (`2k = 6 < 7`), the `4 × 4` shift matrix is
    upper-triangular with ones on the diagonal, and the `O(1)` sliding counter agrees with `unitFlag`. -/
theorem example_shift_and_counter :
    shiftEntry 77 3 0 0 = 1 ∧ shiftEntry 77 3 1 1 = 1 ∧
    shiftEntry 77 3 2 2 = 1 ∧ shiftEntry 77 3 3 3 = 1 ∧
    shiftEntry 77 3 1 0 = 0 ∧ shiftEntry 77 3 2 0 = 0 ∧ shiftEntry 77 3 3 2 = 0 ∧
    badCount 77 3 3 = 0 ∧ badCount 77 4 3 = 1 ∧
    badCount 77 4 3 + badFlag 77 4 = badCount 77 3 3 + badFlag 77 7 := by
  have hside : 2 * 3 < (77 : ℕ).minFac := by rw [min_fac_seventy_seven]; decide
  refine ⟨shift_diagonal 77 3 0 hside (by decide),
    shift_diagonal 77 3 1 hside (by decide),
    shift_diagonal 77 3 2 hside (by decide),
    shift_diagonal 77 3 3 hside (by decide),
    shift_below_tri 77 3 1 0 (by decide) hside (by decide) (by decide),
    shift_below_tri 77 3 2 0 (by decide) hside (by decide) (by decide),
    shift_below_tri 77 3 3 2 (by decide) hside (by decide) (by decide),
    by decide, by decide, slide_step 77 3 3⟩

/-- Linear recurrence for cyclic edge-union counts `U_n = 2 U_{n-1} - U_{n-2} + U_{n-3}`. -/
def cycleEdgeCountAux : ℕ → ℕ × ℕ × ℕ
  | 0 => (5, 10, 17)
  | n + 1 =>
    let (a, b, c) := cycleEdgeCountAux n
    (b, c, 2 * c + a - b)

def cycleEdgeCount (r : ℕ) : ℕ :=
  if r < 3 then 0 else (cycleEdgeCountAux (r - 3)).1

/-- W3: Kempner threshold `d(65536) = 18` and exact cycle edge-union count
    `U_79 = 19746989890722951446` (`2^64 < U_79 < 2^65`). -/
theorem example_newton_and_cycle_count :
    ¬ (65536 ∣ Nat.factorial 17) ∧
    (65536 ∣ Nat.factorial 18) ∧
    cycleEdgeCount 3 = 5 ∧
    cycleEdgeCount 4 = 10 ∧
    cycleEdgeCount 5 = 17 ∧
    cycleEdgeCount 6 = 29 ∧
    cycleEdgeCount 79 = 19746989890722951446 ∧
    2 ^ 64 < cycleEdgeCount 79 := by
  decide

/-- Gap-bracket table certifying that all `27 × 28 = 756` corridor cells miss `114189877`. -/
def corridorMissRows : List (ℕ × ℕ × List ℕ) :=
  [ (1, 21371, [0, 53, 213, 297, 362, 416, 465, 509, 549, 587, 622, 656, 687, 718, 747, 775, 802, 828, 854, 878, 902, 926, 949, 971, 993, 1014, 1035, 1055]),
    (2, 30224, [0, 177, 303, 390, 461, 522, 577, 627, 674, 717, 758, 797, 834, 870, 904, 937, 968, 999, 1029, 1058, 1086, 1114, 1140, 1167, 1192, 1217, 1242, 1266]),
    (3, 37017, [0, 231, 357, 449, 525, 591, 651, 705, 756, 803, 848, 891, 931, 970, 1008, 1044, 1079, 1112, 1145, 1177, 1208, 1238, 1268, 1297, 1325, 1353, 1380, 1406]),
    (4, 42743, [0, 107, 311, 427, 517, 594, 662, 724, 781, 833, 883, 930, 975, 1018, 1059, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1406, 1436, 1466, 1494]),
    (5, 47789, [0, 294, 426, 526, 610, 684, 751, 812, 869, 922, 973, 1021, 1066, 1110, 1152, 1193, 1233, 1271, 1308, 1344, 1379, 1413, 1447, 1479, 1511, 1543, 1573, 1603]),
    (6, 52350, [0, 264, 418, 528, 619, 699, 770, 835, 896, 952, 1006, 1057, 1105, 1151, 1196, 1239, 1280, 1321, 1360, 1398, 1435, 1471, 1506, 1540, 1574, 1607, 1639, 1671]),
    (7, 56544, [0, 143, 365, 496, 599, 687, 765, 836, 901, 961, 1018, 1073, 1124, 1173, 1220, 1266, 1310, 1352, 1394, 1434, 1472, 1510, 1547, 1583, 1619, 1653, 1687, 1720]),
    (8, 60448, [0, 74, 355, 497, 606, 699, 781, 854, 922, 986, 1045, 1102, 1155, 1206, 1255, 1303, 1348, 1392, 1435, 1477, 1517, 1556, 1595, 1632, 1669, 1705, 1740, 1774]),
    (9, 64115, [0, 160, 392, 531, 640, 734, 816, 891, 961, 1025, 1086, 1143, 1198, 1250, 1301, 1349, 1396, 1441, 1485, 1527, 1569, 1609, 1648, 1687, 1725, 1761, 1797, 1833]),
    (10, 67583, [0, 44, 370, 521, 638, 736, 823, 901, 973, 1040, 1103, 1163, 1220, 1274, 1326, 1376, 1424, 1471, 1516, 1560, 1603, 1644, 1685, 1725, 1763, 1801, 1838, 1875]),
    (11, 70882, [0, 212, 432, 573, 685, 782, 868, 946, 1018, 1085, 1149, 1209, 1266, 1321, 1374, 1424, 1473, 1521, 1566, 1611, 1654, 1697, 1738, 1778, 1818, 1856, 1894, 1931]),
    (12, 74034, [0, 259, 463, 602, 715, 812, 898, 977, 1050, 1118, 1183, 1244, 1302, 1357, 1411, 1462, 1512, 1560, 1607, 1653, 1697, 1740, 1782, 1823, 1863, 1902, 1941, 1979]),
    (13, 77057, [0, 248, 464, 608, 723, 823, 912, 993, 1067, 1137, 1203, 1266, 1325, 1382, 1437, 1489, 1540, 1589, 1637, 1684, 1729, 1773, 1816, 1858, 1899, 1939, 1978, 2017]),
    (14, 79966, [0, 296, 497, 638, 753, 853, 942, 1023, 1098, 1169, 1235, 1299, 1359, 1416, 1472, 1525, 1577, 1627, 1675, 1722, 1768, 1813, 1856, 1899, 1940, 1981, 2021, 2060]),
    (15, 82773, [0, 377, 554, 688, 799, 897, 984, 1065, 1140, 1211, 1277, 1340, 1401, 1459, 1514, 1568, 1620, 1670, 1719, 1767, 1813, 1858, 1902, 1945, 1987, 2028, 2069, 2108]),
    (16, 85487, [0, 214, 465, 622, 747, 854, 949, 1035, 1114, 1189, 1258, 1325, 1388, 1448, 1506, 1562, 1615, 1667, 1718, 1767, 1815, 1861, 1907, 1951, 1994, 2037, 2078, 2119]),
    (17, 88118, [0, 215, 471, 631, 758, 866, 963, 1050, 1131, 1206, 1277, 1344, 1408, 1470, 1528, 1585, 1640, 1693, 1744, 1794, 1842, 1889, 1935, 1980, 2024, 2068, 2110, 2151]),
    (18, 90673, [0, 321, 533, 682, 804, 910, 1004, 1091, 1171, 1246, 1317, 1384, 1448, 1509, 1568, 1625, 1680, 1733, 1785, 1835, 1883, 1931, 1977, 2023, 2067, 2110, 2153, 2195]),
    (19, 93158, [0, 410, 595, 735, 852, 955, 1048, 1134, 1213, 1288, 1358, 1425, 1489, 1550, 1609, 1666, 1721, 1774, 1826, 1876, 1925, 1973, 2020, 2065, 2110, 2154, 2197, 2239]),
    (20, 95578, [0, 393, 588, 733, 853, 959, 1053, 1141, 1221, 1297, 1369, 1437, 1502, 1564, 1624, 1682, 1738, 1792, 1845, 1896, 1946, 1994, 2042, 2088, 2133, 2177, 2221, 2264]),
    (21, 97938, [0, 313, 542, 699, 828, 938, 1038, 1128, 1212, 1290, 1364, 1434, 1500, 1564, 1626, 1685, 1742, 1797, 1851, 1903, 1954, 2003, 2052, 2099, 2145, 2190, 2235, 2278]),
    (22, 100243, [0, 387, 592, 742, 867, 975, 1073, 1163, 1246, 1324, 1398, 1468, 1534, 1598, 1660, 1719, 1777, 1832, 1886, 1938, 1989, 2039, 2088, 2135, 2182, 2227, 2272, 2315]),
    (23, 102496, [0, 407, 609, 759, 883, 993, 1091, 1181, 1265, 1344, 1418, 1488, 1556, 1620, 1682, 1742, 1800, 1856, 1910, 1963, 2015, 2065, 2114, 2162, 2209, 2255, 2300, 2344]),
    (24, 104700, [0, 266, 529, 700, 836, 953, 1057, 1152, 1239, 1321, 1398, 1471, 1541, 1607, 1671, 1732, 1792, 1849, 1905, 1959, 2012, 2063, 2114, 2162, 2210, 2257, 2303, 2348]),
    (25, 106859, [0, 268, 534, 706, 844, 962, 1067, 1163, 1252, 1334, 1412, 1486, 1556, 1623, 1688, 1750, 1810, 1868, 1924, 1979, 2032, 2084, 2135, 2184, 2233, 2280, 2327, 2372]),
    (26, 108975, [0, 146, 489, 676, 821, 945, 1054, 1152, 1243, 1328, 1408, 1483, 1555, 1623, 1689, 1752, 1814, 1873, 1930, 1986, 2040, 2093, 2144, 2194, 2243, 2291, 2338, 2385]),
    (27, 111051, [0, 199, 511, 695, 840, 963, 1072, 1171, 1262, 1347, 1427, 1503, 1575, 1644, 1710, 1774, 1836, 1895, 1953, 2009, 2064, 2117, 2169, 2219, 2269, 2317, 2364, 2411]) ]

def verifyTable (n b : ℕ) : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | a, (a', h, ws) :: rest =>
    decide (a' = a) && rowOkay n a h ws b && verifyTable n b (a + 1) rest

theorem valid_table (n b start : ℕ) (rows : List (ℕ × ℕ × List ℕ))
    (hok : verifyTable n b start rows = true) :
    ∀ a, start ≤ a → a < start + rows.length → ∀ j, j ≤ b → trialCell n a j = 1 := by
  induction rows generalizing start with
  | nil => intro a ha hlt; simp at hlt; omega
  | cons entry rest ih =>
    rcases entry with ⟨a', h, ws⟩
    simp only [verifyTable, Bool.and_eq_true, decide_eq_true_eq] at hok
    intro a ha hlt j hj
    rcases eq_or_lt_of_le ha with rfl | hgt
    · exact certify_row n start h ws b hok.1.2 j hj
    · exact ih (start + 1) hok.2 a (by omega) (by simp at hlt; omega) j hj

/-- W4: Machine-checked 27-bit corridor miss on `114189877 = 10007 * 11411` (`756` cells). -/
theorem example_corridor_miss :
    10007 * 11411 = (114189877 : ℕ) ∧ (114189877 : ℕ).size = 27 ∧
      fastCorridor 114189877 27 = 1 := by
  have h1 : 26 < (114189877 : ℕ).size := Nat.lt_size.mpr (by decide)
  have h2 : (114189877 : ℕ).size ≤ 27 := Nat.size_le.mpr (by decide)
  have htab : verifyTable 114189877 27 1 corridorMissRows = true := by decide
  have hlen : corridorMissRows.length = 27 := rfl
  refine ⟨by decide, by omega, blank_corridor _ _ ?_⟩
  intro a lo hi j hj
  exact valid_table 114189877 27 1 corridorMissRows htab a lo (by omega) j hj

/-- Binary modular exponentiation proved equivalent to `b ^ e % n` for fast kernel checks. -/
def modPowAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % n
  | fuel + 1, base, e, acc =>
    if e = 0 then acc % n
    else
      let acc' := if e % 2 = 1 then (acc * base) % n else acc % n
      modPowAux n fuel ((base * base) % n) (e / 2) acc'

private theorem mod_pow_aux_spec (n fuel base e acc : ℕ) (hf : e < 2 ^ fuel) :
    modPowAux n fuel base e acc = (acc * base ^ e) % n := by
  induction fuel generalizing base e acc with
  | zero =>
    have he : e = 0 := by omega
    subst he; simp [modPowAux]
  | succ fuel ih =>
    unfold modPowAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [he, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at hf; omega
      rw [ih _ _ _ hhalf]
      have hpow : ((base * base) % n) ^ (e / 2) ≡ (base * base) ^ (e / 2) [MOD n] :=
        (Nat.mod_modEq (base * base) n).pow (e / 2)
      have hsq : (base * base) ^ (e / 2) = base ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        have hstep : ((acc * base) % n) * ((base * base) % n) ^ (e / 2) ≡
            (acc * base) * base ^ (2 * (e / 2)) [MOD n] := by
          rw [← hsq]
          exact (Nat.mod_modEq (acc * base) n).mul hpow
        have hrhs : (acc * base) * base ^ (2 * (e / 2)) = acc * base ^ e := by
          conv_rhs => rw [hdecomp, pow_succ]
          ring
        rw [hrhs] at hstep
        exact hstep
      · simp only [hodd, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) := by omega
        have hstep : (acc % n) * ((base * base) % n) ^ (e / 2) ≡
            acc * base ^ (2 * (e / 2)) [MOD n] := by
          rw [← hsq]
          exact (Nat.mod_modEq acc n).mul hpow
        rw [← hdecomp] at hstep
        exact hstep

def modPow (n base e : ℕ) : ℕ := modPowAux n 20 (base % n) e 1

private theorem mod_pow_eq (n base e : ℕ) (he : e < 2 ^ 20) :
    modPow n base e = base ^ e % n := by
  unfold modPow
  rw [mod_pow_aux_spec n 20 (base % n) e 1 he, one_mul]
  exact (Nat.mod_modEq base n).pow e

/-- Quadratic-algebra multiplication and fast binary powering in `(Z/N)[u]/(u^2 - d)`. -/
def quadMul (d n : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  let d' := d % n
  ((x.1 * y.1 + d' * (x.2 * y.2 % n)) % n, (x.1 * y.2 + x.2 * y.1) % n)

def quadPowAux (d n : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then quadMul d n acc base else acc
      quadPowAux d n fuel (quadMul d n base base) (e / 2) acc'

def quadPow (d n : ℕ) (base : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  quadPowAux d n 20 base e (1 % n, 0)

/-- W5: `N = 1891 = 31 * 61` simultaneously hits the close-square corridor at `(a, j) = (2, 1)`,
    exhibits the multiplicative half-sum clock `C = 902, J = 2`, and the norm-1 distance phase
    `z^945 = z^(-15) = (1220, 1831)` with `d = -1 ≡ 1890 [MOD 1891]`. -/
theorem example_dual_phase_landmark :
    31 * 61 = 1891 ∧
    trialCell 1891 2 1 = 31 ∧
    2 ^ 902 % 1891 = 2 ^ 2 % 1891 ∧
    3 ^ 902 % 1891 = 3 ^ 2 % 1891 ∧
    5 ^ 902 % 1891 = 5 ^ 2 % 1891 ∧
    quadPow 1890 1891 (1601, 1455) 945 = (1220, 1831) ∧
    quadPow 1890 1891 (1601, 1891 - 1455) 15 = (1220, 1831) ∧
    (2 * 1220) % 1891 = 549 := by
  have hroot : corrRoot 1891 2 = 122 := by
    unfold corrRoot
    have hlo : 122 ≤ (4 * 2 * 1891).sqrt := Nat.le_sqrt.mpr (by decide)
    have hhi : (4 * 2 * 1891).sqrt < 123 := Nat.sqrt_lt.mpr (by decide)
    omega
  have hcell : trialCell 1891 2 1 = 31 := by
    have hhit := (square_hit 1891 2 123 1 (by decide)).2
    rw [hroot] at hhit
    exact hhit.trans (by decide)
  have h2 : 2 ^ 902 % 1891 = 2 ^ 2 % 1891 := by
    rw [← mod_pow_eq 1891 2 902 (by decide)]; decide
  have h3 : 3 ^ 902 % 1891 = 3 ^ 2 % 1891 := by
    rw [← mod_pow_eq 1891 3 902 (by decide)]; decide
  have h5 : 5 ^ 902 % 1891 = 5 ^ 2 % 1891 := by
    rw [← mod_pow_eq 1891 5 902 (by decide)]; decide
  refine ⟨by decide, hcell, h2, h3, h5, by decide, by decide, by decide⟩

/-- W6: On `N = 3569 = 43 * 83` with `d = 3`, `z = (28/22, 10/22) = (1948, 3245)` has local orders
    `44` and `82` (`g = 2`, `lcm = 1804`): all four exponents `{20, 636, 1168, 1784}` share the
    same trace (`Re`), while only `1784 ≡ -20 [MOD 1804]` matches the full element `z^1784`. -/
theorem example_four_trace_peaks :
    43 * 83 = 3569 ∧
    (22 * 1948) % 3569 = 28 ∧
    (22 * 3245) % 3569 = 10 ∧
    (quadPow 3 3569 (1948, 3245) 20).1 = (quadPow 3 3569 (1948, 3245) 1784).1 ∧
    (quadPow 3 3569 (1948, 3245) 636).1 = (quadPow 3 3569 (1948, 3245) 1784).1 ∧
    (quadPow 3 3569 (1948, 3245) 1168).1 = (quadPow 3 3569 (1948, 3245) 1784).1 ∧
    quadPow 3 3569 (1948, 3245) 20 ≠ quadPow 3 3569 (1948, 3245) 1784 ∧
    quadPow 3 3569 (1948, 3245) 636 ≠ quadPow 3 3569 (1948, 3245) 1784 ∧
    quadPow 3 3569 (1948, 3245) 1168 ≠ quadPow 3 3569 (1948, 3245) 1784 := by
  decide

/-- W7: Steinfeld-Zheng vs. unshifted center squaring at `α = 3, D = 8` on
    `N = 183641 = 409 * 449` (`[429, 454]`): globally 4 candidates `{429, 435, 443, 453}` vs.
    7 candidates `{429, 435, 437, 443, 445, 451, 453}`, and per fixed root `r = 1`: 1 vs. 4
    sign-filtered candidates, with parity-shifted `t^2 ≡ N + 16 [MOD 128]` pinning `429`. -/
theorem example_steinfeld_zheng_gap :
    409 * 449 = 183641 ∧
    41 * 73 = 2993 ∧
    ((List.range' 429 26).filter (fun t => decide (t % 32 ∈ [5, 13, 19, 27]))) =
      [429, 435, 443, 453] ∧
    ((List.range' 429 26).filter (fun t => decide (t * t % 16 = 183641 % 16))) =
      [429, 435, 437, 443, 445, 451, 453] ∧
    ((List.range' 429 26).filter (fun t => decide (t * t % 16 = 183641 % 16 ∧ t % 4 = 1))) =
      [429, 437, 445, 453] ∧
    ((List.range' 429 26).filter (fun t => decide (t * t % 128 = (183641 + 16) % 128 ∧ t % 4 = 1))) =
      [429] ∧
    ((List.range' 55 4).filter (fun t => decide (t % 32 ∈ [1, 7, 25, 31]))) = [57] ∧
    ((List.range' 55 4).filter (fun t => decide (t * t % 16 = 2993 % 16))) = [55, 57] := by
  decide

/-- W8: Montgomery curve `10y^2 = x^3 + x` at `P = (2, 1), ℓ = 11`:
    primitive multiples `2P = (9, 40)`, `3P = (242, 5041)` (`11^2 ∣ 242`, `11^3 ∤ 242`),
    `5P = (19892544722, 1273704721)` (`11 ∤ d_0 e_0`), `6P = (642780541615689, 124286848883560)`:
    unnormalized `5P + 2P` has `11^2 ∣ gcd(X, Z)` and `11^3 ∤ gcd(X, Z)`, while `6P + P`
    has `11 ∤ gcd(X, Z)` for the exact same rational point `7P` (`X_1 Z_2 = Z_1 X_2`). -/
theorem example_montgomery_two_contents :
    let R1 := xaddRaw (19892544722 : ℤ) 1273704721 9 40 242 5041
    let R2 := xaddRaw (642780541615689 : ℤ) 124286848883560 2 1 19892544722 1273704721
    R1.1 * R2.2 = R1.2 * R2.1 ∧
    (11 ^ 2 : ℤ) ∣ R1.1 ∧ (11 ^ 2 : ℤ) ∣ R1.2 ∧
    ¬ ((11 ^ 3 : ℤ) ∣ R1.1 ∧ (11 ^ 3 : ℤ) ∣ R1.2) ∧
    ¬ ((11 : ℤ) ∣ R2.1 ∧ (11 : ℤ) ∣ R2.2) ∧
    chainContent (.add (.leaf 0) (.leaf 0) (.leaf 0) 2) = 2 ∧
    chainContent (.add (.leaf 0) (.leaf 0) (.leaf 0) 0) = 0 := by
  decide

end CacheBarriers
