module

public import AbsoluteShtuka.Recognition.VectorGap
public import AbsoluteShtuka.Profiles.Comparisons
public import AbsoluteShtuka.Recognition.Multiplicity

@[expose] public section

/-! A common, discrete threshold scale suffices on *nested* unary pairs.
Each query still comes from the full synchronous closure, including limits. -/
noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework AbsoluteShtuka.Realization AbsoluteShtuka.Profiles Sync
open scoped ENNReal

def threshold (m n : ℕ) := ENNReal.ofReal ((m : ℝ) / 2 ^ n)

theorem between {x y : ℝ≥0∞} (h : x < y) :
    ∃ m n, x < threshold m n ∧ threshold m n < y := by
  obtain ⟨b,_,l,r⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have xf := ne_top_of_lt h
  have gap := (ENNReal.lt_ofReal_iff_toReal_lt xf).mp l
  obtain ⟨n,hpow⟩ := pow_unbounded_of_one_lt (1 / (b - x.toReal)) (show (1:ℝ) < 2 by norm_num)
  have d : 0 < (2:ℝ)^n := by positivity
  have u := (div_lt_iff₀ (sub_pos.mpr gap)).mp hpow
  refine ⟨⌊x.toReal * 2 ^ n⌋₊ + 1,n,?_,?_⟩
  · rw [threshold, ENNReal.lt_ofReal_iff_toReal_lt xf, lt_div_iff₀ d, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) r
    rw [div_le_iff₀ d,Nat.cast_add,Nat.cast_one]
    have f := Nat.floor_le (show 0 ≤ x.toReal * 2 ^ n from by positivity)
    linarith

theorem recover_number {x y : ℝ≥0∞}
    (h : ∀ m n, x < threshold m n ↔ y < threshold m n) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · obtain ⟨m,n,l,r⟩ := between e
    exact (lt_asymm r ((h m n).mp l)).elim
  · exact e
  · obtain ⟨m,n,l,r⟩ := between e
    exact (lt_asymm r ((h m n).mpr l)).elim

/-- On a unit interval only finitely many thresholds at level n are needed. -/
theorem resolution {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (h : ∀ m : ℕ, m ≤ 2^n → (x < m / (2:ℝ)^n ↔ y < m / (2:ℝ)^n)) :
    |x - y| < 1 / 2^n := by
  have d : 0 < (2:ℝ)^n := by positivity
  have side (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
      (u : ∀ m : ℕ, m ≤ 2^n → a < m / (2:ℝ)^n → b < m / (2:ℝ)^n) :
      b - a < 1 / 2^n := by
    let m := ⌊a * 2^n⌋₊ + 1
    have l : a * 2^n < (m:ℝ) := by
      simpa [m] using Nat.lt_floor_add_one (a * 2^n)
    have r : (m:ℝ) ≤ a * 2^n + 1 := by
      simpa [m] using Nat.floor_le (mul_nonneg ha d.le)
    have b' : b * 2^n < (m:ℝ) := by
      by_cases e : m ≤ 2^n
      · exact (lt_div_iff₀ d).mp (u m e ((lt_div_iff₀ d).mpr l))
      · have big : (2:ℝ)^n < m := by exact_mod_cast lt_of_not_ge e
        exact lt_of_le_of_lt (mul_le_of_le_one_left d.le hb) big
    rw [lt_div_iff₀ d, sub_mul]
    linarith
  rw [abs_sub_lt_iff]
  exact ⟨side y x hy.1 hx.2 (fun m e => (h m e).mpr),
    side x y hx.1 hy.2 (fun m e => (h m e).mp)⟩

theorem grid_example :
    (∀ m : ℕ, ((1:ℝ) / 2 < m / 4 ↔ (5:ℝ) / 8 < m / 4)) ∧
    (1:ℝ) / 2 < 5 / 8 ∧ ¬ (5:ℝ) / 8 < 5 / 8 := by
  refine ⟨fun m => ?_, by norm_num, lt_irrefl _⟩
  rcases le_or_gt m 2 with e | e
  · have a : (m:ℝ) ≤ 2 := by exact_mod_cast e
    constructor <;> intro h <;> linarith
  · have a : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m from e)
    constructor <;> intro h <;> linarith

namespace Pair
variable {R : Type} [CommRing R] {M N : Space R} (P : Pair M N)

def Nested : Prop := ∀ {x y : SubAt M Unit} {u v}, P.link x u → P.link y v →
  y ≤ x → v ≤ u → ∀ m n, M.rel x y < threshold m n ↔ N.rel u v < threshold m n

theorem nested_iff : P.Nested ↔ P.Unary := by
  constructor
  · intro h x y u v a b q _
    have e := recover_number (h a (P.meet a b) inf_le_left inf_le_left)
    rw [M.rel_inf,N.rel_inf] at e
    rw [e]
  · intro h x y u v a b _ _ m n
    rw [P.scalar h a b]
end Pair

variable {A B : ArithmeticGaussianGeometry}
def Observations (A B : ArithmeticGaussianGeometry) : Prop :=
  (least A B).r.Nested ∧ (∀ p, ((least A B).l p).Nested) ∧ ∀ p, ((least A B).s p).Nested

theorem observations_iff : Observations A B ↔ Tests A B := by
  simp only [Observations,Tests,Matches,Pair.nested_iff]

theorem recognition (ha : Verified A) (hb : Verified B) :
    Observations A B ↔ ∃! f : Maps A B, IsIso f :=
  observations_iff.trans (classification ha hb)

theorem carrier_boundary :
    Verified Ω ∧ Verified Realization.Carriers.larger ∧ Observations Ω Realization.Carriers.larger ∧
    (∃! f : Maps Ω Realization.Carriers.larger, IsIso f) ∧
    ∀ p, ∀ f : (Ω.res p).M.W → (Realization.Carriers.larger.res p).M.W, ¬ Function.Surjective f := by
  obtain ⟨a,b,c,d⟩ := Carriers.vector_gap
  exact ⟨a.1,b.1,(recognition a.1 b.1).mpr c,c,d⟩

theorem local_maps (ha : Verified A) (hb : Verified B) (h : Observations A B) :
    Comparison.Linked A B := by
  obtain ⟨f,k,_⟩ := (recognition ha hb).mp h
  exact Relation.EqvGen.rel _ _ fun p => ⟨f.l p,fun x y => ((k.localFull p).2 x y).symm⟩

theorem kernel_iff (ha : Verified A) (r s : Profile) :
    Observations (realize A r) (realize A s) ↔ r = s := by
  refine ⟨fun h => Comparison.kernel_link
    (local_maps (realized A ha r) (realized A ha s) h),?_⟩
  rintro rfl
  exact observations_iff.mpr (reflexive _)

theorem width_iff (ha : Verified A) (r s : Profile) :
    Observations (regularModel A r) (regularModel A s) ↔ r = s := by
  refine ⟨fun h => Comparison.regular_link
    (local_maps (((spectrum ha).2.1 r).1) (((spectrum ha).2.1 s).1) h),?_⟩
  rintro rfl
  exact observations_iff.mpr (reflexive _)

theorem depth_iff (ha : Verified A) (h k : Depth) :
    Observations (deep A h) (deep A k) ↔ h = k := by
  refine ⟨fun u => DepthTest.depth_link A h k
    (local_maps (deep_verified A h ha).1 (deep_verified A k ha).1 u),?_⟩
  rintro rfl
  exact observations_iff.mpr (reflexive _)

/-- In each of the three local families even the reductions themselves are retained. -/
theorem same_ranks (F : Family A) (p : Nat.Primes) {i j : Type} [Fintype i] [Fintype j]
    (t : Matrix j i (AlgebraicClosureZMod p)) (S : A.M.Sub i) :
    FiniteMassSubmoduleSystem.rank (M := ((Family.result F).res p).M) (((Family.result F).red p S).map t) =
      FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map t) := rfl

open Cardinal in
/-- The two main conclusions on the same family, for an arbitrary finite panel. -/
theorem finite_panel (ha : Verified A) (L : Panel) :
    #(Set.range (hidden A L)) = 𝔠 ∧
    (∀ s, Verified (hidden A L s)) ∧
    (∀ s t p q, q ≠ 0 → (q ∈ L p ∨ ∃ l : Nat.Primes, q = (l.val : ℤ)) →
      readings (hidden A L s) p q = readings (hidden A L t) p q) ∧
    ∀ s t, (Observations (hidden A L s) (hidden A L t) ↔ s = t) ∧
      (Comparison.Linked (hidden A L s) (hidden A L t) ↔ s = t) := by
  have good : ∀ s, Verified (hidden A L s) := fun s => (deep_verified A (depths L s) ha).1
  refine ⟨hidden_continuum A L,good,hidden_agreement A L,fun s t => ?_⟩
  have sep : Comparison.Linked (hidden A L s) (hidden A L t) → s = t := by
    intro c
    have eq := DepthTest.depth_link A (depths L s) (depths L t) c
    funext p
    have e := Nat.add_left_cancel (congrFun eq p)
    cases u : s p <;> cases v : t p <;> simp_all
  refine ⟨⟨fun o => sep (local_maps (good s) (good t) o),?_⟩,⟨sep,?_⟩⟩
  · rintro rfl
    exact observations_iff.mpr (reflexive _)
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- The concrete inverse problem in the power tower, before choosing the base. -/
theorem read_power (A : ArithmeticGaussianGeometry) (h : Depth) (p : Nat.Primes) (n : ℕ) :
    readings (deep A h) p (↑(p.val ^ n)) =
      (↑(min n (h p)), (n : ℝ≥0∞) + (min n (h p) : ℕ)) := by
  let : Fact p.val.Prime := ⟨p.2⟩
  have e : (↑(p.val ^ n) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ p.2.ne_zero)
  have v : padicValInt p (↑(p.val ^ n)) = n :=
    padicValInt.of_nat.trans (Nat.multiplicity_prime_pow _)
  rw [depth_formula A h p _ e, v]

/-- Each power needs just the strict comparison with its own exponent. -/
theorem at_exponent (A : ArithmeticGaussianGeometry) (h : Depth) (p : Nat.Primes) (n : ℕ) :
    (readings (deep A h) p (↑(p.val ^ n))).1 < threshold n 0 ↔ h p < n := by
  rw [read_power,threshold]
  simp

/-- These tests actually occur among the synchronized measurements. -/
theorem kernel_test {A B : ArithmeticGaussianGeometry} (o : Observations A B)
    (p : Nat.Primes) (q : ℤ) (m n : ℕ) :
    (readings A p q).1 < threshold m n ↔ (readings B p q).1 < threshold m n := by
  let P := (least A B).l p
  exact o.2.1 p (P.pre (mult q) (P.zero Unit)) (P.zero Unit) bot_le bot_le m n

/-- The common first two answers and both distinct answers at the third power. -/
theorem depth_example (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    let R := fun h n : ℕ => readings (deep A (fun _ => h)) p (↑(p.val ^ n))
    R 2 1 = (1,2) ∧ R 4 1 = (1,2) ∧ R 2 2 = (2,4) ∧ R 4 2 = (2,4) ∧
    R 2 3 = (2,5) ∧ R 4 3 = (3,6) ∧ R 2 4 = (2,6) ∧ R 4 4 = (4,8) ∧
    R 1 1 = (1,2) ∧ R 1 2 = (1,3) := by
  dsimp only
  simp only [read_power]
  norm_num [min_def]

/-- The first true bit is exactly the successor of the depth, with no positivity assumption. -/
theorem first_drop (A : ArithmeticGaussianGeometry) (h : Depth) (p : Nat.Primes) :
    IsLeast {n : ℕ | (readings (deep A h) p (↑(p.val ^ n))).1 < threshold n 0} (h p + 1) := by
  refine ⟨(at_exponent A h p _).mpr (Nat.lt_succ_self _), ?_⟩
  intro n hn
  exact Nat.succ_le_of_lt ((at_exponent A h p n).mp hn)

#print axioms first_drop
#print axioms read_power
#print axioms at_exponent
#print axioms kernel_test
#print axioms depth_example

#print axioms finite_panel
#print axioms resolution
#print axioms grid_example
#print axioms between
#print axioms recover_number
#print axioms Pair.nested_iff
#print axioms observations_iff
#print axioms recognition
#print axioms carrier_boundary
#print axioms local_maps
#print axioms kernel_iff
#print axioms width_iff
#print axioms depth_iff
#print axioms same_ranks
end AbsoluteShtuka.Recognition
