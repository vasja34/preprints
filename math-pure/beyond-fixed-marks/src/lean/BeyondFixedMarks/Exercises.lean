module

public import BeyondFixedMarks.Cost
public import BeyondFixedMarks.Observers
public import BeyondFixedMarks.Menus
public import BeyondFixedMarks.Cyclic
public import UnaryHeights.Finite.Readings

@[expose] public section

noncomputable section
namespace BeyondFixedMarks.Exercises
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open BeyondFixedMarks.Local HeightTest.Depth

theorem two_halves (A : ArithmeticGaussianGeometry) :
    num A (appendBlocks (.bot Unit) (block (gauge 0) 1) 2) = 3/4 ∧
    num A (appendBlocks (.bot Unit) (block (gauge 0) 2) 2) = 7/16 ∧
    num A ((gauge 0).sup (gauge 0)) = 1/2 := by
  simp only [row_rank,MinimalSystems.half]
  refine ⟨by norm_num,by norm_num,?_⟩
  change FiniteMassSubmoduleSystem.rank (M := A.M) (ev A (gauge 0) ⊔ ev A (gauge 0)) = _
  rw [sup_idem]
  exact MinimalSystems.half A

theorem first_stages (b : Bool) :
    let s := schedule (1/2) b
    s.count 0 = 2 ∧ s.count 1 = 16 ∧ s.width 0 = (if b then 2 else 1) ∧
    s.width 1 = (if b then 6 else 4) ∧ s.copies 2 = (if b then 100 else 66) := by
  cases b <;> norm_num [Schedule.copies,Finset.sum_range_succ,schedule,budget]

theorem third (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ∃ x : Unary, num A x = 1/3 ∧
    Shadow A p (chain x (schedule (1/3) false)) ∧ ¬ Shadow A p (chain x (schedule (1/3) true)) ∧
    num A (appendBlocks (.bot Unit) (block x 1) 3) = 19/27 ∧
    num A (appendBlocks (.bot Unit) (block x 2) 3) = 217/729 := by
  obtain ⟨r,e⟩ := MinimalSystems.all_sizes (1/3) (by norm_num) (by norm_num)
  have a := (tie A p (gauge r) (by norm_num : (0:ℝ) < 1/3) (by norm_num)).mpr (e A)
  exact ⟨gauge r,e A,a.1,a.2,by rw [row_rank,e]; norm_num,by rw [row_rank,e]; norm_num⟩

theorem no_blocks (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Unary) :
    ¬ Shadow A p (chain x ⟨fun _ => 1,fun _ => 0,fun _ => Nat.one_pos⟩) := by
  let s : Schedule := ⟨fun _ => 1,fun _ => 0,fun _ => Nat.one_pos⟩
  have k (n) : chain x s n = .bot Unit := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  change ¬ Shadow A p (chain x s)
  rw [shadow,Covers]
  simp only [k,iSup_const]
  intro h
  have q : num A (.bot Unit) = 0 := FiniteMassSubmoduleSystem.rank_bot
  rw [num,h,show FiniteMassSubmoduleSystem.rank (M := A.M) (⊤ : A.M.Sub Unit) = 1 from A.mass] at q
  exact one_ne_zero q

theorem short_full (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    let s : Schedule := ⟨fun _ => 1,fun k => if k = 0 then 1 else 0,fun _ => Nat.one_pos⟩
    Shadow A p (chain (RankComparison.full Unit) s) ∧ Summable (s.load 1) := by
  intro s
  have e : num A (RankComparison.full Unit) = 1 := by rw [num,full_ev]; exact A.mass
  refine ⟨(rank_one _ _ _ _ e).mpr ⟨0,by simp [s]⟩,?_⟩
  exact summable_of_ne_finset_zero (s := {0}) (fun k h => by simp_all [Schedule.load,s])

theorem scalar_floor (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (a t : ℕ) :
    (place A p).rel (floorAt A p Unit a) (floorAt A p Unit t) = ↑(t-a : ℕ) := by
  rw [floorAt,floorAt,HeightTest.gap ((place A p).pow_mem Unit)]
  rw [Fintype.card_unit,Nat.cast_one,mul_one]
  rcases le_total a t with l|l
  · rw [← Nat.cast_sub l,ENNReal.ofReal_natCast]
  · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,ENNReal.ofReal_of_nonpos (by exact_mod_cast
      (sub_nonpos.mpr (show (t:ℝ) ≤ a by exact_mod_cast l)))]

def pointTest (p : Nat.Primes) (t : ℕ) := Presentation.shifted p t (RankComparison.full Unit)

theorem scalar_test (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n t : ℕ) :
    test A p n (pointTest p t) = floorAt A p Unit (min t n) := by
  rw [test,tube,subInProof,pointTest,Presentation.unit]
  rcases le_total t n with l|l
  · rw [min_eq_left l,sup_eq_left.mpr (sub_add_cancel_sub_nonneg_le
      (by exact_mod_cast l : (t:ℝ) ≤ n) h_ss_identity_mem)]
  · rw [min_eq_right l,sup_eq_right.mpr (sub_add_cancel_sub_nonneg_le
      (by exact_mod_cast l : (n:ℝ) ≤ t) h_ss_identity_mem)]

theorem scalar_row (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (a b n t : ℕ) :
    difference A p (floorAt A p Unit a) (floorAt A p Unit b) n (pointTest p t) =
      ↑((min t n - a) - (min t n - b) : ℕ) := by
  rw [difference,scalar_test,scalar_floor,scalar_floor,← ENNReal.natCast_sub]

theorem scalar_max (a b n t : ℕ) :
    ((min t n - a) - (min t n - b)) ≤ min b n - min a n ∧
    ((min b n - a) - (min b n - b)) = min b n - min a n := by omega

theorem depth_numbers (p : Nat.Primes) :
    audit (model (fun _ => 3)) p ((p.val^3 : ℕ) : ℤ) =
      audit (model (fun _ => 4)) p ((p.val^3 : ℕ) : ℤ) ∧
    audit (model (fun _ => 3)) p ((p.val^4 : ℕ) : ℤ) = (3,3) ∧
    audit (model (fun _ => 4)) p ((p.val^4 : ℕ) : ℤ) = (4,4) ∧
    audit (model (fun _ => 5)) p ((p.val^5 : ℕ) : ℤ) =
      audit (model (fun _ => 6)) p ((p.val^5 : ℕ) : ℤ) ∧
    audit (model (fun _ => 5)) p ((p.val^6 : ℕ) : ℤ) = (5,5) ∧
    audit (model (fun _ => 6)) p ((p.val^6 : ℕ) : ℤ) = (6,6) := by
  simp only [powers]
  norm_num

/-- At a half no rounding is lost. Index k denotes round k+1. -/
theorem half_load (b : Bool) (k : ℕ) :
    (schedule (1/2) b).load (1/2) k = if b then (1/2)^(k+1) else 1 := by
  have u (n : ℕ) : budget (1/2) n = 2^n := by
    unfold budget
    rw [one_div, ← inv_pow]
    rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ) : ℝ) by norm_num,← Nat.cast_pow,Nat.ceil_natCast]
  rw [load_eq,u]
  push_cast
  rw [← mul_pow]
  norm_num

/-- If a fresh row has total size one it leaves at most half of its starting gap.
The proof uses only the product rule and Bernoulli's inequality. -/
theorem covers_half {x : ℝ} (z : 0 ≤ x) (b : x ≤ 1) (m : ℕ) (q : m*x = 1) :
    (1-x)^m ≤ 1/2 := by
  have a : 2 ≤ (1+x)^m := by
    have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ x) m
    linarith
  have u : (1+x)^m * (1-x)^m ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr b))
    nlinarith [sq_nonneg x]
  have l := mul_le_mul_of_nonneg_right a (pow_nonneg (sub_nonneg.mpr b) m)
  linarith

theorem weak_half (N : ℕ) :
    (schedule (1/2) false).miss (1/2) N ≤ (1/2)^N := by
  let s := schedule (1/2) false
  change s.miss (1/2) N ≤ _
  induction N with
  | zero => simp [Schedule.miss]
  | succ n ih =>
    have d : s.load (1/2) n = 1 := half_load false n
    rw [Schedule.miss_succ,pow_succ (1/2 : ℝ) n]
    exact mul_le_mul ih (covers_half (by positivity)
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) _ d)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _) (by positivity)

/-- The first strict round misses 9/16. All subsequent rows combined can fill
at most another half, even if their overlaps are ignored. -/
theorem strict_half (N : ℕ) :
    1/16 + (1/2 : ℝ)^(N+1) ≤ (schedule (1/2) true).miss (1/2) (N+1) := by
  let s := schedule (1/2) true
  change _ ≤ s.miss (1/2) (N+1)
  induction N with
  | zero => norm_num [s,Schedule.miss,schedule,budget]
  | succ n ih =>
    let x : ℝ := (1/2) ^ (s.width (n+1))
    have z : 0 ≤ x := by unfold x; positivity
    have l : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e : (s.count (n+1) : ℝ) * x = (1/2)^(n+1+1) := half_load true (n+1)
    have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -x) (s.count (n+1))
    rw [← sub_eq_add_neg,mul_neg,e] at h
    have d : s.miss (1/2) (n+1) ≤ 1 := by
      have a (j : ℕ) : s.miss (1/2) j ≤ 1 := by
        induction j with
        | zero => simp [Schedule.miss]
        | succ m h =>
          rw [Schedule.miss_succ]
          refine (mul_le_of_le_one_right
            (s.miss_pos (by norm_num) (by norm_num) m).le ?_).trans h
          exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
            (sub_le_self _ (by positivity))
      exact a _
    have v := mul_le_mul_of_nonneg_left h
      (s.miss_pos (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n+1)).le
    have w := mul_le_mul_of_nonneg_right d (by positivity : (0:ℝ) ≤ (1/2)^(n+1+1))
    rw [Schedule.miss_succ (N := n+1)]
    change _ ≤ s.miss (1/2) (n+1) * (1-x)^s.count (n+1)
    rw [pow_succ (1/2 : ℝ) (n+1)] at v w ⊢
    linarith

end BeyondFixedMarks.Exercises
