module

public import UnaryHeights.Comparison.Scale

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.InfAssocFromRowsTheory
open IntegralRealization IntegralRealization.Balance
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]

-- Integer observations of all arities, without an assumed rational comparison.
theorem integral (h : Transfers A B p) (t : Matrix j i ℤ) (e : Form i) :
    localRank A p t (ev A e) ≤ localRank B p t (ev B e) := by
  obtain ⟨l,sz,hl⟩ := compress p t e
  rw [hl,hl]
  clear hl sz
  induction l with
  | nil => exact le_rfl
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (transfer_iff.mp h q) ih

theorem identity [DecidableEq i] (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (e : Form i) :
    localRank A p (1 : Matrix i i ℤ) (ev A e) = num A e := by
  rw [← forced]
  unfold ztest test
  rw [int_matrix_cast_one,matrix_eq_s,A.rank_red]
  rfl

theorem rational (h : Transfers A B p) : Profiles A B := by
  apply squeeze_profile
  intro k _ e
  classical
  rw [← identity A p,← identity B p]
  exact integral h _ _

theorem dominates (h : Transfers A B p) :
    Dominates A p B (arrow (rational h)) := by
  intro k l _ _ _ X hx
  obtain ⟨e,rfl⟩ := (terms A X).mp hx
  rw [on_terms (marked (rational h))]
  exact integral h _ _

theorem read_eq (h : Transfers A B p) (q : Probe) : read A p q = read B p q := by
  have z := rigid A p (sndZ q.vars Unit) (ev A q.term) B _ (numerical (rational h)) (dominates h)
  rw [on_terms (marked (rational h))] at z
  exact z

theorem reverse (h : Transfers A B p) : Transfers B A p :=
  transfer_iff.mpr fun q => (read_eq h q).ge

-- At a single prime, only the order relation among last-coordinate readings is needed.
def Ranking (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ q r, read A p q < read A p r → read B p q < read B p r

def reference (r : ℚ) := row (1 : Matrix Unit Unit ℤ) (gauge r)
theorem reference_read (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (r : ℚ) :
    read A p (reference r) = num A (gauge r) :=
  (read_row A p _ _).trans ((forced A p _ _).trans (identity A p _))

theorem ranking_iff : Ranking A B p ↔ Transfers A B p := by
  constructor
  · intro h q r u
    have v := h (reference r) q
    rw [reference_read,reference_read] at v
    exact v u
  · intro h q r
    rw [read_eq h q,read_eq h r]
    exact id

theorem canonical (h : Transfers A B p) (a : RankConstruction.FixedRanks A) (b : RankConstruction.FixedRanks B) :
    Coincide A p B (arrow (rational h)) :=
  (criterion A p B _ (numerical (rational h)) a b).mp (dominates h)

theorem contrast (h : ¬ Profiles A B) (p : Nat.Primes) :
    (∃ q r, Above A p q r ∧ ¬ Above B p q r) ∧
    (∃ q r, Above B p q r ∧ ¬ Above A p q r) := by
  have f : ¬ Transfers A B p := fun d => h (rational d)
  have g : ¬ Transfers B A p := fun d => f (reverse d)
  unfold Transfers at f g
  push Not at f g
  exact ⟨f,g⟩

end RankComparison
