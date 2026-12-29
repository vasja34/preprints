module

public import HiddenDimension.Grow

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {x a : Grid n}

abbrev Probe (n : ℕ) := Option (Level n × Level n)

noncomputable def gauge (x : Grid n) : Probe n → ℝ
  | none => |height x|
  | some ij => x ij.1 ij.2

noncomputable def active (x : Grid n) :=
  univ.filter fun i => 0 < gauge x i

noncomputable def rest (x a : Grid n) (w : ℝ) : Grid n :=
  fun i j => x i j - w * a i j

theorem Frame.gauge_pos (f : Frame x) (k : Probe n) : 0 ≤ gauge x k := by
  cases k with
  | none => exact abs_nonneg _
  | some ij => exact f.pos _ _

theorem Tree.witness (t : Tree a) : (active a).Nonempty := by
  have e : ∃ i j, 0 < a i j := by
    by_contra! b
    apply t.nonzero
    funext i j
    exact le_antisymm (b i j) (t.pos i j)
  obtain ⟨i,j,b⟩ := e
  exact ⟨some (i,j),mem_filter.mpr ⟨mem_univ _,b⟩⟩

theorem height_rest (x a : Grid n) (w : ℝ) :
    height (rest x a w) = height x - w * height a := by
  have eq (j : Level n) : jumps (rest x a w) j = jumps x j - w * jumps a j := by
    unfold jumps
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp [rest]
  unfold height
  simp_rw [eq,sum_sub_distrib,← mul_sum]
  unfold rest
  ring

theorem volume_rest (x a : Grid n) (w : ℝ) :
    volume (rest x a w) = volume x - w * volume a := by
  simp only [volume,row,rest,sum_sub_distrib,← mul_sum]
  ring

theorem Flow.remainder (f : Flow x) (t : Flow a) (w : ℝ)
    (le : ∀ k, w * gauge a k ≤ gauge x k) : Flow (rest x a w) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j
    exact sub_nonneg.mpr (le (some (i,j)))
  · intro i j h
    simp [rest,f.low i j h,t.low i j h]
  · intro i
    simp [rest,f.zero,t.zero]
  · intro j nz
    unfold rest
    rw [sum_sub_distrib,← mul_sum,f.bal j nz,t.bal j nz]
    simp only [row,sum_sub_distrib,← mul_sum]
    ring

theorem same_side {u v w : ℝ} (h : 0 ≤ u → 0 ≤ v) (l : u ≤ 0 → v ≤ 0)
    (b : w * |v| ≤ |u|) :
    |u-w*v| = |u| - w * |v| ∧
    max u 0 = w * max v 0 + max (u-w*v) 0 := by
  rcases le_total 0 u with a|a
  · rw [abs_of_nonneg (h a),abs_of_nonneg a] at b
    rw [abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg a,abs_of_nonneg (h a),
      max_eq_left a,max_eq_left (h a),max_eq_left (sub_nonneg.mpr b)]
    exact ⟨rfl,by ring⟩
  · rw [abs_of_nonpos (l a),abs_of_nonpos a,mul_neg] at b
    have q : u - w*v ≤ 0 := by linarith
    rw [abs_of_nonpos q,abs_of_nonpos a,abs_of_nonpos (l a),
      max_eq_right a,max_eq_right (l a),max_eq_right q]
    exact ⟨by ring,by ring⟩

theorem Flow.peel (f : Flow x) (ne : x ≠ 0) :
    ∃ (a : Grid n) (w : ℝ), Tree a ∧ 0 < w ∧ Flow (rest x a w) ∧
      (active (rest x a w)).card < (active x).card ∧
      max (height x) 0 = w * max (height a) 0 + max (height (rest x a w)) 0 := by
  obtain ⟨a,t,s,h,l⟩ := supported_tree f ne
  have positive : ∀ k ∈ active a, 0 < gauge x k := by
    intro k m
    have p := (mem_filter.mp m).2
    cases k with
    | some ij => exact s _ _ p
    | none =>
      change 0 < |height a| at p
      apply abs_pos.mpr
      intro e
      exact (abs_pos.mp p) (le_antisymm (l e.le) (h e.ge))
  obtain ⟨k,hk,r⟩ := exists_min_image (active a) (fun k => gauge x k / gauge a k) t.witness
  let w := gauge x k / gauge a k
  have kp := (mem_filter.mp hk).2
  have wp : 0 < w := div_pos (positive k hk) kp
  have le (i : Probe n) : w * gauge a i ≤ gauge x i := by
    by_cases p : 0 < gauge a i
    · exact (le_div_iff₀ p).mp (r i (mem_filter.mpr ⟨mem_univ _,p⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos wp.le (le_of_not_gt p)).trans (f.gauge_pos _)
  have sign := same_side h l (show w * |height a| ≤ |height x| from le none)
  have eq (i : Probe n) : gauge (rest x a w) i = gauge x i - w * gauge a i := by
    cases i with
    | none => simpa only [gauge,height_rest] using sign.1
    | some ij => rfl
  refine ⟨a,w,t,wp,f.remainder t.toFlow w le,card_lt_card ?_,?_⟩
  · rw [ssubset_def]
    constructor
    · intro i m
      have y := (mem_filter.mp m).2
      rw [eq] at y
      exact mem_filter.mpr ⟨mem_univ _,by linarith [mul_nonneg wp.le (t.gauge_pos i)]⟩
    · intro inc
      have y := (mem_filter.mp (inc (show k ∈ active x from
        mem_filter.mpr ⟨mem_univ _,positive _ hk⟩))).2
      rw [eq,show w * gauge a k = gauge x k from div_mul_cancel₀ _ kp.ne',sub_self] at y
      exact lt_irrefl _ y
  · rw [height_rest]
    exact sign.2

end LastCut
