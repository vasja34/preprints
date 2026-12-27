module

public import History.NestedExperiment

@[expose] public section

/-! The specific two auxiliary marks have a testable restriction
against the raised X. This calculation does not use a normal law. -/
namespace History
noncomputable section
open Sector Module

def auxiliaryX (large : Bool) (i : Tile) (b : Bool) :=
  partMeet (auxiliaryBlock large i.1 b) (tileX true i)

def mixedCount (large : Bool) (i : Tile) :=
  2*(partCount (auxiliaryX large i true) : ℝ) + (partCount (auxiliaryX large i false) : ℝ)

theorem raised_auxiliary (c : Calibrated) (large : Bool) :
    (fourMeasure c).d (secondCut large ⊓ blocks (tileX true)) =
      ∑ i, tileWeight c.w i * mixedCount large i / 3 := by
  have eq : secondCut large ⊓ blocks (tileX true) = fun s : State =>
      part (auxiliaryX large s.1 s.2.2.2) := funext fun _ => part_meet _ _
  rw [eq]
  change integralSum c.w c.p
    (fun s => (finrank Scalar (part (auxiliaryX large s.1 s.2.2.2)) : ℝ)) = _
  simp only [part_rank]
  exact tag_sum c.w c.p (fun i b => (partCount (auxiliaryX large i b) : ℝ))

def balance (i : Tile) : ℝ :=
  mixedCount true i - mixedCount false i - (partCount (tileX true i) : ℝ)

theorem signed_counts (i j k : Bool) :
    balance (pairs,i,j,k) = 0 ∧
    balance (ordinary,i,j,k) + balance (tilted,i,j,k) =
      2*((j.toNat : ℝ) - (i.toNat : ℝ)) := by
  cases i <;> cases j <;> cases k <;>
    norm_num [balance,mixedCount,auxiliaryX,partMeet,auxiliaryBlock,tileX,lineMeet,
      partCount,lineCount,Bool.toNat]

theorem zero_balance (w : Weights) : ∑ s, tileWeight w s * balance s = 0 := by
  rw [Fintype.sum_prod_type,sum_sectors]
  have h (i : Bool × Bool × Bool) : balance (pairs,i) = 0 := (signed_counts _ _ _).1
  simp only [h,mul_zero,Finset.sum_const_zero,zero_add, ← Finset.sum_add_distrib]
  have inner (a : Bool × Bool × Bool) :
      tileWeight w (ordinary,a) * balance (ordinary,a) +
          tileWeight w (tilted,a) * balance (tilted,a) =
      atom w (innerLevel a.1) (innerLevel a.2.1) (innerLevel a.2.2) *
          ((a.2.1.toNat : ℝ) - (a.1.toNat : ℝ)) := by
    rw [show tileWeight w (tilted,a) = tileWeight w (ordinary,a) from rfl, ← mul_add,
      (signed_counts a.1 a.2.1 a.2.2).2]
    simp [tileWeight]
    ring
  simp only [inner,Fintype.sum_prod_type,Fintype.sum_bool,innerLevel,atom,Bool.false_eq_true,
    ite_true,ite_false,Bool.toNat]
  ring

theorem middle_third (c : Calibrated) :
    (fourMeasure c).d (secondCut true ⊓ (fourPair c true).B.cuts.u .x) -
      (fourMeasure c).d (secondCut false ⊓ (fourPair c true).B.cuts.u .x) = c.p/3 := by
  change (fourMeasure c).d (secondCut true ⊓ blocks (tileX true)) -
      (fourMeasure c).d (secondCut false ⊓ blocks (tileX true)) = c.p/3
  have h : (fourMeasure c).d (blocks (tileX true)) = c.p := (block_singles c true).1
  rw [raised_auxiliary,raised_auxiliary, ← h, block_rank, ← Finset.sum_div,
    ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (· / 3)
  have z := zero_balance c.w
  simp only [balance,mul_sub,Finset.sum_sub_distrib] at z
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mp z

end
end History
