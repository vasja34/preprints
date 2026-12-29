module

public import HiddenDimension.Crossings
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

namespace LastCut
open Finset

variable {n : ℕ} {x a : Grid n} {r : Level n}

abbrev Record (n : ℕ) := (Level n → ℝ) × (Level n → ℝ) × Grid n

noncomputable def view (full : Bool) (x : Grid n) : Record n :=
  (row x,fun i => x i i,if full then x else 0)

def polytope (n : ℕ) (full : Bool) : Set (Record n) :=
  {v | ∃ x : Grid n, Flow x ∧ volume x = 1 ∧ view full x = v}

noncomputable def normed (x : Grid n) : Grid n := (volume x)⁻¹ • x

theorem row_scale (u : ℝ) (x : Grid n) (i : Level n) :
    row (u • x) i = u * row x i := by simp [row,mul_sum]

theorem volume_scale (u : ℝ) (x : Grid n) : volume (u • x) = u * volume x := by
  rw [volume,volume,row_scale];ring

theorem Flow.scale (f : Flow x) {u : ℝ} (h : 0 ≤ u) : Flow (u • x) := by
  refine ⟨⟨fun i j => mul_nonneg h (f.pos i j),?_,?_⟩,?_⟩
  · intro i j l
    simp [f.low i j l]
  · intro i
    simp [f.zero]
  · intro j p
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,f.bal _ p,row_scale]
    ring

theorem Flow.normal (f : Flow x) (p : 0 < volume x) :
    Flow (normed x) ∧ volume (normed x) = 1 :=
  ⟨f.scale (inv_pos.mpr p).le,by rw [normed,volume_scale,inv_mul_cancel₀ p.ne']⟩

theorem normed_mask (u : Grid n) (p : 0 < volume u) : mask (normed u) = mask u := by
  ext i
  rw [mem_mask,mem_mask,normed,row_scale]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr p)

theorem Path.normal_data (p : Path a r) (full : Bool) :
    view full (normed a) ∈ polytope n full :=
  ⟨_,(p.normal (p.size_pos p.nonzero)).1,(p.normal (p.size_pos p.nonzero)).2,rfl⟩

theorem Path.rigid (p : Path a r) (f : Flow x) (v : volume x = 1)
    (diag : ∀ i, 0 < x i i → i = r)
    (rows : ∀ i, 0 < row x i → 0 < row a i)
    (tight : ∀ i, i ≠ 0 → 0 < row a i → Unskipped x i) :
    x = normed a := by
  have h := p.force f (p.inherit f diag rows tight)
  have e : x = x r r • a := funext fun i => funext fun j => h i j
  have y := congrArg volume e
  rw [volume_scale,v] at y
  have w : x r r = (volume a)⁻¹ :=
    (eq_inv_of_mul_eq_one_left y.symm)
  exact e.trans (by rw [w];rfl)

theorem Path.same_mask {y : Grid n} {s : Level n} (p : Path a r) (b : Path y s)
    (e : mask a = mask y) : normed y = normed a := by
  have h (i : Level n) : 0 < row y i ↔ 0 < row a i := by
    cases i using Fin.cases
    · have v := p.size_pos p.nonzero
      have w := b.size_pos b.nonzero
      unfold volume at *
      exact ⟨fun _ => by linarith,fun _ => by linarith⟩
    · rw [← mem_mask,← mem_mask,e]
  have rs : r = s := le_antisymm
    (b.order _ p.root_ne ((h r).mpr (p.at_root.trans_le (p.row_ge _ _)))).1
    (p.order _ b.root_ne ((h s).mp (b.at_root.trans_le (b.row_ge _ _)))).1
  subst s
  have z := b.size_pos b.nonzero
  have g := b.normal z
  refine p.rigid g.1 g.2 ?_ ?_ ?_
  · intro i a
    by_contra w
    simp [normed,b.root,w] at a
  · intro i a
    rw [normed,row_scale] at a
    exact (h i).mp ((mul_pos_iff_of_pos_left (inv_pos.mpr z)).mp a)
  · intro i nz a u v l t
    simp [normed,(b.order i nz ((h i).mpr a)).2 u v l t]

theorem Flow.cut_path (f : Flow x) (v : volume x = 1) (p : Path a r)
    (s : ∀ i j, 0 < a i j → 0 < x i j) :
    ∃ y, Flow y ∧ volume y = 1 ∧ ∃ u w : ℝ,
    0 < u ∧ 0 < w ∧ u+w = 1 ∧ u • normed a + w • y = x := by
  let spt := univ.filter fun k : Level n × Level n => 0 < a k.1 k.2
  have sn : spt.Nonempty := ⟨(r,r),mem_filter.mpr ⟨mem_univ _,p.at_root⟩⟩
  obtain ⟨ij,m,b⟩ := exists_min_image spt (fun ij => x ij.1 ij.2 / a ij.1 ij.2) sn
  let d := x ij.1 ij.2 / a ij.1 ij.2
  have h := (mem_filter.mp m).2
  have q : 0 < d := div_pos (s _ _ h) h
  have z := p.size_pos p.nonzero
  let k := min d ((volume a)⁻¹ / 2)
  have kp : 0 < k := lt_min q (half_pos (inv_pos.mpr z))
  have up : k * volume a < 1 := by
    rw [← lt_div_iff₀ z,one_div]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr z))
  have g : Flow (rest x a k) := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i j
      apply sub_nonneg.mpr
      by_cases l : 0 < a i j
      · exact (le_div_iff₀ l).mp ((min_le_left d _).trans
          (b (i,j) (mem_filter.mpr ⟨mem_univ _,l⟩)))
      · exact (mul_nonpos_of_nonneg_of_nonpos kp.le (le_of_not_gt l)).trans (f.pos _ _)
    · intro i j l
      simp [rest,f.low i j l,p.low i j l]
    · intro i
      simp [rest,f.zero,p.zero]
    · intro j nz
      unfold rest
      rw [sum_sub_distrib,← mul_sum,f.bal j nz,p.bal j nz]
      simp only [row,sum_sub_distrib,← mul_sum]
      ring
  have pos : 0 < volume (rest x a k) := by rw [volume_rest,v];exact sub_pos.mpr up
  have y := g.normal pos
  refine ⟨_,y.1,y.2,k * volume a,volume (rest x a k),mul_pos kp z,pos,?_,?_⟩
  · rw [volume_rest,v];ring
  · rw [normed,normed,smul_smul,smul_smul,mul_assoc,mul_inv_cancel₀ z.ne',mul_one,
      mul_inv_cancel₀ pos.ne',one_smul]
    funext i j
    simp [rest]

end LastCut
