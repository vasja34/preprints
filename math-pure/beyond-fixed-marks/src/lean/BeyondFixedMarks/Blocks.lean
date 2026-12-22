module

public import BeyondFixedMarks.Series
public import UnaryHeights.Comparison.Shadow

@[expose] public section

/-! The support belongs to the syntax. All choices precede evaluation in a geometry. -/

noncomputable section
namespace BeyondFixedMarks
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.FiniteMassSubmoduleSystem RankComparison

abbrev Unary := Form Unit
abbrev Sites := Finset MixedAlphabetIndex
variable {i j : Type} [Fintype i] [Fintype j]

def sites : {i : Type} → [Fintype i] → Form i → Sites
  | _, _, .gen a => a.1.property.choose
  | _, _, @SubmoduleEval.bot _ _ _ _ _ => ∅
  | _, _, @SubmoduleEval.sup _ _ _ _ _ x y => sites x ∪ sites y
  | _, _, @SubmoduleEval.inf _ _ _ _ _ x y => sites x ∪ sites y
  | _, _, @SubmoduleEval.map _ _ _ _ _ _ _ _ x => sites x
  | _, _, @SubmoduleEval.comap _ _ _ _ _ _ _ _ x => sites x

def supported (A : ArithmeticGaussianGeometry) (I : Sites) (x : Form i) : Prop :=
  GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) i (ev A x)

theorem support (A : ArithmeticGaussianGeometry) (x : Form i) {I : Sites} (h : sites x ⊆ I) :
    supported A I x := by
  induction x with
  | gen a =>
    exact .gen ⟨_,_,a.1.property,a.1.property.choose_spec.elim_condition_mono_finite h,rfl⟩
  | bot _ => exact .bot _
  | inf _ _ u v => exact .inf (u (Finset.union_subset_iff.mp h).1) (v (Finset.union_subset_iff.mp h).2)
  | sup _ _ u v => exact .sup (u (Finset.union_subset_iff.mp h).1) (v (Finset.union_subset_iff.mp h).2)
  | map t _ u => exact .map t (u h)
  | comap t _ u => exact .comap t (u h)

def rename (g : renamingGroup MixedAlphabetIndex) : {i : Type} → [Fintype i] → Form i → Form i
  | _, _, .gen a => .gen (⟨a.1.val.move g.1,a.1.property.move g.2⟩,a.2)
  | _, _, @SubmoduleEval.bot _ _ _ k inst => @SubmoduleEval.bot _ _ _ k inst
  | _, _, @SubmoduleEval.sup _ _ _ _ _ x y => .sup (rename g x) (rename g y)
  | _, _, @SubmoduleEval.inf _ _ _ _ _ x y => .inf (rename g x) (rename g y)
  | _, _, @SubmoduleEval.map _ _ _ _ _ _ _ t x => .map t (rename g x)
  | _, _, @SubmoduleEval.comap _ _ _ _ _ _ _ t x => .comap t (rename g x)

theorem evaluate_rename (A : ArithmeticGaussianGeometry) (g : renamingGroup MixedAlphabetIndex)
    (x : Form i) : ev A (rename g x) = (A.act.hom g).app i (ev A x) := by
  induction x with
  | gen a => exact (A.act_step_eq_step_move g _ _ a.1.property).symm
  | bot i => exact (A.act.hom g).app_eq_bot.symm
  | inf _ _ u v => exact (congrArg₂ (· ⊓ ·) u v).trans ((A.act.hom g).app_identity _ _).symm
  | sup _ _ u v => exact (congrArg₂ (· ⊔ ·) u v).trans ((A.act.hom g).app_sup _ _).symm
  | map t _ u => exact (congrArg (Sub.map t) u).trans ((A.act.hom g).app_map _ _).symm
  | comap t _ u => exact (congrArg (Sub.comap t) u).trans ((A.act.hom g).app_comap _ _).symm

open KerMkEqBijectiveOfFiniteTheory

def fresh (x y : Unary) : Unary :=
  rename (disjoint_eq_move (sites x ∪ sites y)).choose_spec.choose y

theorem independent (A : ArithmeticGaussianGeometry) (x y : Unary) :
    num A (fresh x y) = num A y ∧ num A (x.inf (fresh x y)) = num A x * num A y := by
  let I := sites x ∪ sites y
  let J := (disjoint_eq_move I).choose
  let g := (disjoint_eq_move I).choose_spec.choose
  have hx : supported A I x := support _ _ Finset.subset_union_left
  have hy : supported A I y := support _ _ Finset.subset_union_right
  have hd : Disjoint I J := (disjoint_eq_move I).choose_spec.choose_spec.1
  have act : ev A (fresh x y) = (A.act.hom g).app Unit (ev A y) := evaluate_rename A g y
  have hz : supported A J (fresh x y) := by
    unfold supported
    rw [act]
    refine (A.act.hom g).matrix_ne_nat_abs (fun _ h => ?_) hy
    obtain ⟨u,a,hu,hi,rfl⟩ := h
    obtain ⟨m,n⟩ := (disjoint_eq_move I).choose_spec.choose_spec.2.2
    exact .gen ⟨_,a,hu.move g.2,hi.move m n,A.act_step_eq_step_move g u a hu⟩
  have d : num A (fresh x y) = num A y := by unfold num; rw [act,A.rank_act]
  have z := A.prod I J hd _ _ hx hz
  rw [unary_tensor] at z
  exact ⟨d,z.trans (congrArg (num A x * ·) d)⟩

def block (x : Unary) : ℕ → Unary
  | 0 => RankComparison.full Unit
  | n+1 => let b := block x n; b.inf (fresh b x)

def appendBlocks (y x : Unary) : ℕ → Unary
  | 0 => y
  | m+1 => let b := appendBlocks y x m; b.sup (fresh b x)

def chain (x : Unary) (s : Schedule) : ℕ → Unary
  | 0 => .bot Unit
  | n+1 => appendBlocks (chain x s n) (block x (s.width n)) (s.count n)

theorem block_rank (A : ArithmeticGaussianGeometry) (x : Unary) (n : ℕ) :
    num A (block x n) = num A x ^ n := by
  induction n with
  | zero => rw [block, pow_zero, num, full_ev]; exact A.mass
  | succ n ih => rw [block, (independent A _ _).2, ih, pow_succ]

theorem append_le (A : ArithmeticGaussianGeometry) (y x : Unary) (m : ℕ) :
    ev A y ≤ ev A (appendBlocks y x m) := by
  induction m with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (show ev A (appendBlocks y x n) ≤
      ev A (appendBlocks y x n) ⊔ ev A (fresh (appendBlocks y x n) x) from le_sup_left)

theorem append_rank (A : ArithmeticGaussianGeometry) (y x : Unary) (m : ℕ) :
    1 - num A (appendBlocks y x m) = (1 - num A y) * (1 - num A x)^m := by
  induction m with
  | zero => rw [appendBlocks,pow_zero,mul_one]
  | succ n ih =>
    let z := appendBlocks y x n
    have e : num A (z.sup (fresh z x)) + num A (z.inf (fresh z x)) =
        num A z + num A (fresh z x) := rank_sup_add_rank_inf (M := A.M) _ _
    rw [(independent A z x).2,(independent A z x).1] at e
    rw [appendBlocks, pow_succ, ← mul_assoc, ← ih]
    change 1 - num A (z.sup (fresh z x)) = (1 - num A z) * (1 - num A x)
    linarith

theorem row_rank (A : ArithmeticGaussianGeometry) (x : Unary) (n m : ℕ) :
    num A (appendBlocks (.bot Unit) (block x n) m) = 1 - (1 - num A x ^ n)^m := by
  have e := append_rank A (.bot Unit) (block x n) m
  rw [block_rank, show num A (.bot Unit) = 0 from rank_bot,sub_zero,one_mul] at e
  linarith

theorem chain_mono (A : ArithmeticGaussianGeometry) (x : Unary) (s : Schedule) :
    Monotone (fun k => ev A (chain x s k)) :=
  monotone_nat_of_le_succ fun _ => append_le _ _ _ _

theorem chain_rank (A : ArithmeticGaussianGeometry) (x : Unary) (s : Schedule) (N : ℕ) :
    1 - num A (chain x s N) = s.miss (num A x) N := by
  induction N with
  | zero => simp only [chain,show num A (.bot Unit) = 0 from rank_bot, sub_zero,
      Schedule.miss,Finset.range_zero,Finset.prod_empty]
  | succ n ih => rw [chain,append_rank,block_rank,ih,Schedule.miss_succ]

end BeyondFixedMarks
