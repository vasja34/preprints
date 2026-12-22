module

public import UnaryHeights.Finite.Flags

@[expose] public section

/-! Emit the unobserved partner of each operation. An emitted partner is split
into unary expressions, never recursively asked for another partner. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.FiniteMassSubmoduleSystem RankComparison
set_option maxHeartbeats 900000

variable {i : Type} [Fintype i]

/-- Auxiliary list for the rational ground language, retaining the original depth. -/
def seedPartners (n : ℕ) : {j : Type} → [Fintype j] → Form j → List Unary
  | _, _, .gen _ => []
  | _, _, @SubmoduleEval.bot _ _ _ _ _ => []
  | _, _, @SubmoduleEval.inf _ _ _ _ f x y =>
    letI := f
    flag (.seed n (x.sup y)) ++ seedPartners n x ++ seedPartners n y
  | _, _, @SubmoduleEval.sup _ _ _ _ f x y =>
    letI := f
    flag (.seed n (x.inf y)) ++ seedPartners n x ++ seedPartners n y
  | _, _, @SubmoduleEval.map _ _ _ _ k f g t x =>
    letI := f
    letI := g
    flag (.seed n (x.inf ((SubmoduleEval.bot k).comap t))) ++ seedPartners n x
  | _, _, @SubmoduleEval.comap _ _ _ j _ f g t x =>
    letI := f
    letI := g
    flag (.seed n (((RankComparison.full j).map t).sup x)) ++ seedPartners n x

theorem ranks_pair (A : ArithmeticGaussianGeometry) (x y : Form i) :
    num A (x.sup y) + num A (x.inf y) = num A x + num A y :=
  rank_sup_add_rank_inf (M := A.M) (ev A x) (ev A y)

theorem seed_constant (A B : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (n : ℕ) (e : Form i) :
    (Word.seed n e).height A p + heightSum A p (seedPartners n e) =
      (Word.seed n e).height B p + heightSum B p (seedPartners n e) := by
  induction e with
  | gen a =>
    have h : num A (.gen a) = num B (.gen a) :=
      (A.toGaussianGeometry.step_eq_norm a.1.property a.2).trans
        (B.toGaussianGeometry.step_eq_norm a.1.property a.2).symm
    simp only [Word.closed_form, seedPartners, total_nil, h]
  | bot j =>
    have h : num A (.bot j) = num B (.bot j) :=
      (FiniteMassSubmoduleSystem.rank_bot (M := A.M) (ι := j)).trans
        (FiniteMassSubmoduleSystem.rank_bot (M := B.M) (ι := j)).symm
    simp only [Word.closed_form, seedPartners, total_nil, h]
  | inf x y u v | sup x y u v =>
    simp only [seedPartners, total_append, flag_total, Word.closed_form] at *
    linear_combination u + v + (n : ℝ) * ranks_pair A x y - (n : ℝ) * ranks_pair B x y
  | map t x u =>
    simp only [seedPartners, total_append, flag_total, Word.closed_form] at *
    linear_combination u - (n : ℝ) * RankComparison.split A t x +
      (n : ℝ) * RankComparison.split B t x
  | comap t x u =>
    simp only [seedPartners, total_append, flag_total, Word.closed_form] at *
    linear_combination u + (n : ℝ) * RankComparison.pre A t x -
      (n : ℝ) * RankComparison.pre B t x

/-- Partners for integral operations and all seed terms. -/
def partners : {j : Type} → [Fintype j] → Word j → List Unary
  | _, _, @Word.base _ _ => []
  | _, _, @Word.seed _ f n e => letI := f; seedPartners n e
  | _, _, @Word.move _ f _ x => letI := f; partners x
  | _, _, @Word.add _ _ f g t x y =>
    letI := f
    letI := g
    flag (.cut t x y) ++ partners x ++ partners y
  | _, _, @Word.cut _ _ f g t x y =>
    letI := f
    letI := g
    flag (.add t x y) ++ partners x ++ partners y

theorem constant_total (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Word i) :
    x.height A p + heightSum A p (partners x) = x.height B p + heightSum B p (partners x) := by
  induction x with
  | base j => simp only [Word.ground, partners, total_nil]
  | seed n e => exact seed_constant A B p n e
  | move q x u =>
    rw [partners, Word.offset, Word.offset]
    linarith
  | add t x y u v | cut t x y u v =>
    simp only [partners, total_append, flag_total]
    linarith only [u, v, Word.conservation A p t x y, Word.conservation B p t x y]

end HeightTest
