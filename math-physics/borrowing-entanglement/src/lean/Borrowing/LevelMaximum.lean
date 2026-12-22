module

public import Borrowing.TreeForm
public import Borrowing.Compact

@[expose] public section

/-! Equality of the finite Rayleigh maximum and the overlap after both sorts. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {q k n : ℕ}

/-- Agreement on the first n coordinates suffices for the raw comparison. -/
theorem raw_congr (q : ℕ) {u v : ℕ → ℝ} (he : ∀ i < n, u i = v i) :
    rawCopy q n u = rawCopy q n v := by
  unfold rawCopy
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [he _ h,he _ (lt_of_le_of_lt (Nat.div_le_self i q) h)]

def treeVector (hq : 1 < q) (z : ℕ → ℝ) (h : ∑ j ∈ range (k+1), z j^2 = 1)
    (hp : ∀ j ≤ k, 0 ≤ z j) : Catalyst (q^k) :=
  ⟨fun i => levelList q z i,fun i => div_nonneg (hp _ (depth_bound hq i.isLt))
    (sqrt_nonneg _),radial_unit hq z h⟩

theorem treeVector_entry (hq : 1 < q) (z : ℕ → ℝ) (h : ∑ j ∈ range (k+1), z j^2 = 1)
    (hp : ∀ j ≤ k, 0 ≤ z j) (i : ℕ) (hi : i < q^k) :
    extended (treeVector hq z h hp) i = levelList q z i := by
  rw [extended,dite_eq_left hi]
  rfl

theorem treeVector_raw (hq : 1 < q) (z : ℕ → ℝ) (h : ∑ j ∈ range (k+1), z j^2 = 1)
    (hp : ∀ j ≤ k, 0 ≤ z j) :
    rawCopy q (q^k) (extended (treeVector hq z h hp)) = treeForm q k z :=
  (raw_congr q (treeVector_entry hq z h hp)).trans (radial_form hq k z)

def treeOpt (q k : ℕ) [NeZero q] :=
  1 - best (q^k) (purePair q) (uniform q) ^ 2 / 2

theorem level_upper [NeZero q] (hq : 1 < q) (z : ℕ → ℝ)
    (h : ∑ j ∈ range (k+1), z j^2 = 1) :
    treeForm q k z ≤ treeOpt q k := by
  have hu : ∑ j ∈ range (k+1), |z j|^2 = 1 := by simpa only [sq_abs] using h
  let w := treeVector hq (fun j => |z j|) hu (fun j _ => abs_nonneg _)
  refine (tree_abs q k z).trans ?_
  rw [← treeVector_raw hq _ hu (fun j _ => abs_nonneg _)]
  refine (raw_le_overlap w q).trans ?_
  have hb := pow_le_pow_left₀ (best_nonneg _ _) (best_le w (purePair q) (uniform q)) 2
  unfold treeOpt
  linarith only [hb,overlap_cost w (purePair q) (uniform q)]

theorem level_maximum [NeZero q] (hq : 1 < q) (k : ℕ) :
    IsGreatest {x : ℝ | ∃ z : ℕ → ℝ, ∑ j ∈ range (k+1), z j^2 = 1 ∧
      treeForm q k z = x} (treeOpt q k) := by
  constructor
  · obtain ⟨w,hw⟩ := best_attained (n:=q^k) (purePair q) (uniform q)
    let z := levelRadius q (extended (rearrange w))
    have hu := level_radius_unit hq (rearrange w)
    refine ⟨z,hu,le_antisymm (level_upper hq z hu) ?_⟩
    have h := raw_to_levels hq k (extended (rearrange w))
    rw [raw_rearranged] at h
    refine le_trans ?_ h
    rw [treeOpt,← hw]
    linarith only [overlap_cost w (purePair q) (uniform q)]
  · rintro _ ⟨z,h,rfl⟩
    exact level_upper hq z h

theorem tree_distance [NeZero q] (height : ℕ) :
    best (q^height) (purePair q) (uniform q) = √(2 - 2*treeOpt q height) := by
  rw [treeOpt,show ∀ a : ℝ, 2-2*(1-a^2/2)=a^2 from fun a => by ring,
    sqrt_sq (best_nonneg _ _)]

end Borrowing
