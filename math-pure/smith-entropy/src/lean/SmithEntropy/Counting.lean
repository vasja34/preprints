module

public import SmithEntropy.Transcript
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section

/-! The cardinality in the fixed-schedule bound is the sum of the available depths. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

theorem count_grid (b : 0 < B) :
    (grid B).card = ∑ p ∈ primes B, ⌊Real.log B / Real.log p.val⌋₊ := by
  let T := fun p : Prime => takes p (Nat.log p.val B)
  have e : grid B = (primes B).biUnion T := by
    ext ⟨p,k⟩
    rw [mem_grid,mem_biUnion]
    constructor
    · intro h
      exact ⟨p,(mem_primes _).mpr ((one_layer _ _).trans h),
        (mem_takes ..).mpr ⟨rfl,(Nat.le_log_iff_pow_le p.property.one_lt b.ne').mpr h⟩⟩
    · rintro ⟨l,_,a⟩
      obtain ⟨e,v⟩ := (mem_takes ..).mp a
      change p = l at e
      subst l
      exact (Nat.le_log_iff_pow_le p.property.one_lt b.ne').mp v
  have d : (↑(primes B) : Set Prime).PairwiseDisjoint T := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro q u v
    exact ne ((mem_takes ..|>.mp u).1.symm.trans (mem_takes ..|>.mp v).1)
  rw [e,card_biUnion d]
  apply sum_congr rfl
  intro p _
  rw [show T p = takes p (Nat.log p.val B) from rfl,takes_card,
    ← Real.logb,Real.natFloor_logb_natCast]

end SmithEntropy.Layers
