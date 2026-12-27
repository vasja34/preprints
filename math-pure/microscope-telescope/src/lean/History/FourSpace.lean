module

public import History.Incidence

@[expose] public section

/-! A state specifies a block, a side for the independent Z, its
raised tag and the separate auxiliary tag, in that order. -/
namespace History
noncomputable section
open Module

abbrev State := Tile × Bool × Bool × Bool
abbrev FourSpace := State → Part

def stateWeight (w : Weights) (p : ℝ) (s : State) :=
  tileWeight w s.1 / 2 * (if s.2.2.1 then 2*p else 1-2*p) *
    (if s.2.2.2 then 2/3 else 1/3)

def integralSum (w : Weights) (p : ℝ) (f : State → ℝ) :=
  ∑ s, stateWeight w p s * f s

theorem tag_sum (w : Weights) (p : ℝ) (f : Tile → Bool → ℝ) :
    integralSum w p (fun s => f s.1 s.2.2.2) =
    ∑ i, tileWeight w i * (2*f i true + f i false)/3 := by
  rw [integralSum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,stateWeight,Bool.false_eq_true,ite_true,ite_false]
  ring

theorem plain_sum (w : Weights) (p : ℝ) (f : Tile → ℝ) :
    integralSum w p (fun s => f s.1) = ∑ i, tileWeight w i * f i := by
  rw [tag_sum w p (fun s _ => f s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem state_total {p t : ℝ} {w : Weights} (law : Joint p t w) :
    ∑ s, stateWeight w p s = 1/4 := by
  simpa [integralSum] using (plain_sum w p (fun _ => 1)).trans
    (show (∑ i, tileWeight w i * 1) = 1/4 by simp [tile_total law])

theorem state_positive {p t : ℝ} {w : Weights} (law : Joint p t w) (hp : 0 ≤ p)
    (half : p ≤ 1/2) (s : State) : 0 ≤ stateWeight w p s := by
  have pos : 0 ≤ tileWeight w s.1 := by
    unfold tileWeight
    dsimp only
    split <;> exact div_nonneg (law.positive _ _ _) (by norm_num)
  have a : 0 ≤ 1-2*p := by linarith
  unfold stateWeight
  split <;> split <;> positivity

structure Calibrated where
  p : ℝ
  t : ℝ
  w : Weights
  law : Joint p t w
  lower : 0 ≤ p
  upper : p ≤ 1/2

variable (c : Calibrated)
def fourRank {V : Type} [AddCommGroup V] [Module Scalar V] (a : State → Submodule Scalar V) :=
  integralSum c.w c.p fun i => (finrank Scalar (a i) : ℝ)

theorem four_modular {V : Type} [AddCommGroup V] [Module Scalar V]
    [FiniteDimensional Scalar V] (a b : State → Submodule Scalar V) :
    fourRank c (a ⊔ b) + fourRank c (a ⊓ b) = fourRank c a + fourRank c b := by
  unfold fourRank integralSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sup_apply,Pi.inf_apply,← mul_add,← Nat.cast_add,Submodule.finrank_sup_add_finrank_inf_eq]

def fourMeasure : Measure FourSpace where
  d := fourRank c
  unit := by
    simp only [fourRank,integralSum,Pi.top_apply,finrank_top,finrank_prod,finrank_self,
      ← Finset.sum_mul,state_total c.law]
    norm_num
  positive a := by
    simp only [fourRank,integralSum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (state_positive c.law c.lower c.upper i) (Nat.cast_nonneg _)
  mono := by
    intro a b h
    simp only [fourRank,integralSum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Submodule.finrank_mono (h i))) (state_positive c.law c.lower c.upper i)
  modular := four_modular c

def blocks (f : Tile → Code) : FourSpace := fun s => part (f s.1)
def shared : FourSpace := fun _ => twin
def separate (u : Bool) : FourSpace :=
  fun s => part (oneSide s.2.1 (!u || s.2.2.1))

theorem block_meet (f g : Tile → Code) :
    blocks f ⊓ blocks g = blocks fun s => partMeet (f s) (g s) :=
  funext fun _ => part_meet _ _

theorem block_rank (f : Tile → Code) :
    (fourMeasure c).d (blocks f) = ∑ s, tileWeight c.w s * (partCount (f s) : ℝ) := by
  change integralSum c.w c.p (fun s => (finrank Scalar (part (f s.1)) : ℝ)) = _
  simp only [part_rank]
  exact plain_sum c.w c.p (fun i => (partCount (f i) : ℝ))

theorem twin_size : (fourMeasure c).d shared = 1/2 := by
  change (∑ s, stateWeight c.w c.p s * (finrank Scalar twin : ℝ)) = _
  rw [← Finset.sum_mul,state_total c.law,twin_rank]
  norm_num

theorem twin_block (f : Tile → Code) :
    (fourMeasure c).d (shared ⊓ blocks f) =
    ∑ s, tileWeight c.w s * (twinCount (f s) : ℝ) := by
  change integralSum c.w c.p (fun s => (finrank Scalar ↥(twin ⊓ part (f s.1) : Part) : ℝ)) = _
  simp only [twin_meet]
  exact plain_sum c.w c.p (fun i => (twinCount (f i) : ℝ))

theorem twin_separate (u : Bool) : (fourMeasure c).d (shared ⊓ separate u) = 0 := by
  simp only [fourMeasure,fourRank]
  unfold integralSum
  refine Finset.sum_eq_zero fun s _ => ?_
  change stateWeight c.w c.p s * (finrank Scalar
    ↥(twin ⊓ part (oneSide s.2.1 (!u || s.2.2.1)) : Part) : ℝ) = _
  rw [twin_meet, show lineCount _ = 0 from (side_restrictions _ _).1]
  simp

theorem separate_block (u : Bool) (f : Tile → Code) :
    (fourMeasure c).d (blocks f ⊓ separate u) = (fourMeasure c).d (blocks f) * sizeAt c.p u := by
  rw [block_rank]
  change integralSum c.w c.p (fun s => (finrank Scalar
    ↥(part (f s.1) ⊓ part (oneSide s.2.1 (!u || s.2.2.1)) : Part) : ℝ)) = _
  have count (a : Code) (i k : Bool) :
      finrank Scalar ↥(part a ⊓ part (oneSide i k) : Part) =
      (if k then (if i then lineCount a.1 else lineCount a.2) else 0) := by
    rw [part_meet,part_rank,one_side_meet]
  simp only [count]
  rw [integralSum, Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases u <;>
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,stateWeight,sizeAt,Bool.not_false,Bool.not_true,
      Bool.true_or,Bool.false_or,ite_true,Bool.false_eq_true,ite_false,partCount,
      Nat.cast_add,Nat.cast_zero] <;> ring

theorem separate_rank (u : Bool) : (fourMeasure c).d (separate u) = sizeAt c.p u := by
  let full : Tile → Code := fun _ => (.box true true,.box true true)
  have eq : blocks full = ⊤ := by
    funext i
    simp [blocks,full,part,subPlane,maskPlane,linePart]
  simpa only [eq,top_inf_eq,(fourMeasure c).unit,one_mul] using separate_block c u full
end
end History
