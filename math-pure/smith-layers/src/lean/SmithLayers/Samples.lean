module

public import SmithLayers.Validation
public import SmithLayers.SmithLengths

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

open SmithLayers.Integral
variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {A B C E I W : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype I] [Fintype W]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I] [DecidableEq W]
  {J : Matrix E A ℤ} {K : Matrix E B ℤ} {π : Matrix C E ℤ} {q : W → ℤ}

structure Tape where
  atT : ℝ≥0∞
  common : ℝ≥0∞
  increments : ℕ → ℝ≥0∞

def sample (S T : D.q.M.Sub I) (n : ℕ) : Tape where
  atT := measure p (pureInput T)
  common := measure p (pureInput (S ⊓ T))
  increments i := if i < n then due p (pureInput T) (pureInput S) i else 0

def upto (w : Tape) (k : ℕ) :=
  k * w.atT - ∑ i ∈ Finset.range k, w.increments i

def decode (p : Nat.Primes) (q : W → ℤ) (u n : ℕ) (w : Tape) :=
  (∑ i with q i ≠ 0, upto w (min n (padicValInt p.val (q i)))) +
    (u : ℝ≥0∞) * (upto w n - n * w.common)

include h
theorem identity_read (T : D.q.M.Sub I) :
    measure p (pureInput T) = dim D.q.M T := stationary h p _ 0

theorem recovery (S T : D.q.M.Sub I) {n k : ℕ} (a : k ≤ n) :
    upto (sample p S T n) k = profile D p S T k := by
  rw [upto,profile,← pure_value p S,← pure_value p T,← cutoff h p]
  change ↑k * measure p (pureInput T) - _ = _
  rw [identity_read h,record]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact ite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp hi) a)

/-- Only advances of the original two presentations and two identity readings
    enter the finite answer. A zero position still uses the second identity. -/
theorem sampled_pair (S T : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Smith (π*K) q) :
    cost D p n (pairMap I J K) (pairInput A B S T) =
      decode p q (Fintype.card B - (intMatrixCast ℚ (π*K)).rank) n (sample p S T n) := by
  rw [smith_pair h p S T n j k g, decode,recovery h p S T le_rfl,
    show (sample p S T n).common = _ from identity_read h p (S ⊓ T)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (recovery h p S T (min_le_left _ _)).symm

theorem missing_mass (S : D.q.M.Sub I) (n : ℕ) :
    record p (pureInput (⊥ : D.q.M.Sub I)) (pureInput S) n = 0 ∧
    record p (pureInput S) (pureInput S) n = 0 := by
  rw [cutoff h, cutoff h,pure_value,pure_value,sp_zero h,directed,directed]
  exact ⟨(D.T p).rel_eq_zero_of_le bot_le,(D.T p).rel_eq_zero_of_le le_sup_left⟩

theorem graph_menu (U : D.q.M.Sub I) (e k : ℕ) (lo : 1 ≤ k) (hi : k ≤ e) :
    let S := graph D U 0
    let T := graph D U ((p.val:ℤ)^k)
    D.red p T = D.red p S ∧ S ⊓ T = ⊥ ∧
    full D p (mixed (I ⊕ I) ((p.val:ℤ)^e)) (S.directSum T) = k * dim D.q.M U ∧
    record p (pureInput T) (pureInput S) e = (↑(e-k) : ℝ≥0∞) * dim D.q.M U := by
  intro S T
  unfold S T
  rw [graphs_in_block h,min_eq_right hi,cutoff h,pure_value,pure_value,
    graph_depth h p _ _ (prime_nonzero p k),prime_order]
  exact ⟨graph_reduced h p U _ (dvd_pow_self _ (by omega)),
    graph_disjoint U (prime_nonzero p k),rfl,rfl⟩

end SmithLayers.Observer
