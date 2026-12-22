module

public import UnaryHeights.Finite.Flags

@[expose] public section

/-! Rational witnesses for bounded integer images in a fixed local chart. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open IntegralRealization RankComparison MarkedSystem.LocalCore Matrix
open scoped ENNReal

variable {i j : Type} [Fintype i] [Fintype j]

/-- The rational input can have more coordinates than the local output. -/
structure Presentation (j : Type) where
  vars : Type
  [fin : Fintype vars]
  out : Matrix j vars ℤ
  term : Form vars

attribute [instance] Presentation.fin

namespace Presentation

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

def value (U : Presentation j) : (place A p).Sub j :=
  (A.realize p (ev A U.term)).map U.out

theorem closed (U : Presentation j) : U.value A p ∈ (place A p).C j :=
  (place A p).map_mem_C _ _ (A.isPure_and_localRank_eq_rank _ _).1.1

theorem bounded (U : Presentation j) : U.value A p ≤ (place A p).o.pow j :=
  (A.map_realize_le p U.out _).trans (A.isPure_and_localRank_eq_rank p _).1.2.1

def pair (E : Form i) (F : Form j) : Form (i ⊕ j) :=
  (E.comap (selImpl ℚ (Sum.inl : i → i ⊕ j))).inf
    (F.comap (selImpl ℚ (Sum.inr : j → i ⊕ j)))

theorem eval_pair (E : Form i) (F : Form j) :
    ev A (pair E F) = (ev A E).directSum (ev A F) := by
  rw [direct_sum_submodules_eq_comap]
  rfl

def relation {k : Type} [Fintype k] (E : Form i) (F : Form j)
    (a : Matrix k i ℤ) (b : Matrix k j ℤ) : Form (i ⊕ j) :=
  (pair E F).inf ((SubmoduleEval.bot k).comap (intMatrixCast ℚ (fromCols a b)))

theorem eval_relation {k : Type} [Fintype k] [DecidableEq j] (E : Form i) (F : Form j)
    (a : Matrix k i ℤ) (b : Matrix k j ℤ) :
    (A.realize p (ev A (relation E F a b))).map (sndZ i j) =
      A.realize p (ev A F) ⊓ ((A.realize p (ev A E)).map a).comap b := by
  change (A.realize p (ev A (pair E F) ⊓ Sub.comap (intMatrixCast ℚ (fromCols a b)) ⊥)).map _ = _
  rw [eval_pair, A.realize_inf_comap, A.sub_eq_bot, A.realize_directSum, sndZ,
    MatrixDegreeCalculus.snd_direct_sum_inf_ker]

def join (t : Matrix j i ℤ) (U : Presentation i) (V : Presentation j) : Presentation j :=
  ⟨U.vars ⊕ V.vars, fromCols (t * U.out) V.out, pair U.term V.term⟩

theorem value_join (t : Matrix j i ℤ) (U : Presentation i) (V : Presentation j) :
    (join t U V).value A p = (U.value A p).map t ⊔ V.value A p := by
  unfold value join
  dsimp only
  rw [eval_pair, A.realize_directSum, direct_sum_submodules_identity, Sub.h_identity]

/-- A witness for t a u in im b can equivalently solve b v + t a u = 0. -/
def restrict (t : Matrix j i ℤ) (U : Presentation i) (V : Presentation j) :
    Presentation i := by
  classical
  exact ⟨V.vars ⊕ U.vars, U.out * sndZ V.vars U.vars,
    relation V.term U.term V.out (t * U.out)⟩

theorem value_restrict (t : Matrix j i ℤ) (U : Presentation i) (V : Presentation j) :
    (restrict t U V).value A p = U.value A p ⊓ (V.value A p).comap t := by
  classical
  unfold value restrict
  dsimp only
  rw [← Sub.h_identity, eval_relation, ← Sub.comap_eq_v, map_inf_comap]

def timesP [DecidableEq i] : ℕ → Matrix i i ℤ
  | 0 => 1
  | n+1 => pI p i * timesP n

theorem act [DecidableEq i] (X : (place A p).Sub i) (m : X ∈ (place A p).C i) (n : ℕ) :
    X.map (timesP p n) = (place A p).scale n X := by
  induction n with
  | zero => rw [timesP, matrix_eq_s, Nat.cast_zero, s_identity m]
  | succ n ih =>
    rw [timesP, ← Sub.h_identity, ih, pI,
      A.map_smul_eq_scale_padicValInt p _ ((place A p).scale_mem_C n _ m) _
        (Int.natCast_ne_zero.mpr p.2.ne_zero),
      padicValInt.self p.2.one_lt, Nat.cast_one, Nat.cast_succ, add_comm (n : ℝ),
      ClosedSubmoduleSystem.single_eq_mul _ _ m]

def shifted (n : ℕ) (E : Form i) : Presentation i := by
  classical
  exact ⟨i, timesP p n, E⟩

theorem value_shifted (n : ℕ) (E : Form i) :
    (shifted p n E).value A p = (place A p).scale n (A.realize p (ev A E)) := by
  classical
  exact act A p _ (A.isPure_and_localRank_eq_rank _ _).1.1 _

theorem unit (n : ℕ) :
    (shifted p n (RankComparison.full i)).value A p = (place A p).scale n ((place A p).o.pow i) := by
  rw [value_shifted, full_ev, ArithmeticGaussianGeometry.realize_top]

end Presentation

end HeightTest
