module

public import CommonBounds.Rows

/-! # A product on a square, with comonotonic dependence outside -/

@[expose] public section
noncomputable section
namespace CommonBounds

def blockStart (a b y : ℝ) := if a ≤ y ∧ y ≤ b then a else y
def blockEnd (a b y : ℝ) := if a ≤ y ∧ y ≤ b then b else y
def portion (a b y : ℝ) := min 1 (max 0 ((y-a)/(b-a)))
def blockCopula (a b : ℝ) : Sheet := rowMix (blockStart a b) (blockEnd a b) (portion a b)

variable {a b x y s t : ℝ} {d : ℝ → ℝ}

theorem portion_in (ab : a < b) (ay : a ≤ y) (yb : y ≤ b) :
    portion a b y = (y-a)/(b-a) := by
  have i := sub_pos.mpr ab
  rw [portion,max_eq_right (div_nonneg (sub_nonneg.mpr ay) i.le)]
  exact min_eq_right ((div_le_iff₀ i).mpr (by linarith))

theorem block_knots (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) :
    Knots (blockStart a b) (blockEnd a b) (portion a b) where
  bounds := by
    intro y hy
    unfold blockStart blockEnd UnitPt at *
    split <;> grind
  wt := fun _ _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  mean := by
    intro t _
    unfold blockStart blockEnd
    split
    · rename_i i
      rw [portion_in ab i.1 i.2]
      have p := sub_pos.mpr ab
      field_simp
      ring
    ring
  left := by
    intro x y _ _ _
    unfold blockStart
    split <;> split <;> grind
  right := by
    intro x y _ _ _
    unfold blockEnd
    split <;> split <;> grind
  middle := by
    intro x y _ xy _
    exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right
      (sub_le_sub_right xy _) (sub_nonneg.mpr ab.le)))

theorem block_in (ab : a < b) (ax : a ≤ x) (xb : x ≤ b) (ay : a ≤ y) (yb : y ≤ b) :
    blockCopula a b x y = a+(x-a)*(y-a)/(b-a) := by
  unfold blockCopula rowMix blockStart blockEnd
  rw [ite_eq_left (And.intro ay yb),ite_eq_left (And.intro ay yb),
    min_eq_right ax,min_eq_left xb,portion_in ab ay yb]
  ring

theorem block_out (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (hy : UnitPt y)
    (p : ¬ (a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b)) : blockCopula a b x y = min x y := by
  have h := block_knots a0 ab b1
  by_cases i : a ≤ y ∧ y ≤ b
  · rcases le_total x a with l|l
    · rw [min_eq_left (l.trans i.1)]
      exact h.first hy (by rw [blockStart,ite_eq_left i]; exact l)
    have r : b ≤ x := by grind
    rw [min_eq_right (i.2.trans r)]
    exact h.last hy (by rw [blockEnd,ite_eq_left i]; exact r)
  unfold blockCopula rowMix blockStart blockEnd
  rw [ite_eq_right i,ite_eq_right i]
  ring

theorem block_sym (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (hx : UnitPt x) (hy : UnitPt y) :
    blockCopula a b x y = blockCopula a b y x := by
  by_cases i : a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b
  · obtain ⟨k,l,m,n⟩ := i
    rw [block_in ab k l m n,block_in ab m n k l,mul_comm (x-a)]
  rw [block_out a0 ab b1 hy i,block_out a0 ab b1 hx (by tauto),min_comm]

theorem Knots.bend_x {l u c : ℝ → ℝ} (h : Knots l u c) (hy : UnitPt y) :
    Bends 0 1 (fun t => rowMix l u c t y) := by
  intro x s t _ xs st _
  have g (r : ℝ) : Chord (fun w => min w r) x s t :=
    Chord.infimum (f := id) (g := fun _ => r) (by unfold Chord; simp; linarith)
      (by unfold Chord; linarith) xs st
  have a := g (l y)
  have b := g (u y)
  unfold Chord rowMix at *
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (h.wt hy).2),
    mul_le_mul_of_nonneg_left b (h.wt hy).1]

theorem block_shaped (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) : Shaped (blockCopula a b) := by
  have h := block_knots a0 ab b1
  refine ⟨h.copula,fun _ l r => h.bend_x ⟨l,r⟩,?_⟩
  intro t t0 t1 x y z x0 xy yz z1
  have ht : UnitPt t := ⟨t0,t1⟩
  unfold Chord
  rw [block_sym a0 ab b1 ht ⟨x0,(xy.trans yz).trans z1⟩,
    block_sym a0 ab b1 ht ⟨x0.trans (xy.trans yz),z1⟩,
    block_sym a0 ab b1 ht ⟨x0.trans xy,yz.trans z1⟩]
  exact h.bend_x ht x0 xy yz z1

theorem block_covers (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (limit : d b ≤ a) :
    Covers (BelowDiag d) (blockCopula a b) := by
  intro F f x y hx hy
  by_cases i : a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b
  · obtain ⟨ax,xb,ay,yb⟩ := i
    have hb : UnitPt b := ⟨a0.trans ab.le,b1⟩
    rw [block_in ab ax xb ay yb]
    have h := ((f.1.mono_x hx.1 xb b1 hy).trans (f.1.mono_y hb hy.1 yb b1)).trans (f.2 hb)
    exact (h.trans limit).trans (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr ay)) (sub_nonneg.mpr ab.le)))
  rw [block_out a0 ab b1 hy i]
  exact le_min (f.1.le_x hx hy) (f.1.le_y hx hy)

end CommonBounds
