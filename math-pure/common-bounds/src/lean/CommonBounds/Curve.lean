module

public import CommonBounds.Rows

/-! # The curve principle -/

@[expose] public section
noncomputable section
namespace CommonBounds

/-- A concave upper curve and one-sided inverse conditions. -/
structure Arc (w l : ℝ → ℝ) : Prop where
  up : Increasing w
  down : Increasing l
  into : ∀ ⦃t⦄, UnitPt t → UnitPt (w t)
  back : ∀ ⦃t⦄, UnitPt t → UnitPt (l t)
  above : ∀ ⦃t⦄, UnitPt t → t ≤ w t
  below : ∀ ⦃t⦄, UnitPt t → l t ≤ t
  returns : ∀ ⦃t⦄, UnitPt t → t ≤ w (l t)
  right : ∀ ⦃t⦄, UnitPt t → 0 < l t → w (l t) = t
  bend : Bends 0 1 w

def rowWeight (w l : ℝ → ℝ) (y : ℝ) :=
  if y = 0 then 0 else if y = 1 then 1 else (y-l y)/(w y-l y)

def contactInterpolant (w l : ℝ → ℝ) := rowMix l w (rowWeight w l)
def curveHull (w l : ℝ → ℝ) := alternatingLimit (contactInterpolant w l)

def Boundary (F : Sheet) : Prop :=
  ∀ ⦃t⦄, UnitPt t → 0 ≤ F 0 t ∧ 0 ≤ F t 0 ∧ t ≤ F 1 t ∧ t ≤ F t 1

def Touch (w l : ℝ → ℝ) (F : Sheet) : Prop :=
  ∀ ⦃t⦄, UnitPt t → l t ≤ F (l t) t ∧ t ≤ F (w t) t

variable {w l : ℝ → ℝ} {x y : ℝ} {F : Sheet}

theorem Arc.ends (h : Arc w l) : l 0 = 0 ∧ w 1 = 1 :=
  ⟨le_antisymm (h.below zero_pt) (h.back zero_pt).1,
   le_antisymm (h.into one_pt).2 (h.above one_pt)⟩

theorem Arc.wt (h : Arc w l) (hx : UnitPt x) : UnitPt (rowWeight w l x) := by
  unfold rowWeight
  split
  · exact zero_pt
  split
  · exact one_pt
  rcases ((h.below hx).trans (h.above hx)).eq_or_lt with e|p
  · rw [← e,sub_self,div_zero]
    exact zero_pt
  exact ⟨div_nonneg (sub_nonneg.mpr (h.below hx)) (sub_pos.mpr p).le,
    (div_le_iff₀ (sub_pos.mpr p)).mpr (by linarith [h.above hx])⟩

theorem Arc.mean (h : Arc w l) (hx : UnitPt x) :
    (1-rowWeight w l x)*l x + rowWeight w l x*w x = x := by
  unfold rowWeight
  split
  · subst x
    rw [h.ends.1]
    ring
  split
  · subst x
    rw [h.ends.2]
    ring
  rcases ((h.below hx).trans (h.above hx)).eq_or_lt with e|p
  · linarith only [e,h.above hx,h.below hx,congrArg (fun z => (x-l x)/(w x-l x)*z) e]
  field_simp
  ring

/-- Interior fixed points force the identity, including both endpoints. -/
theorem Arc.fixed (h : Arc w l) (a : 0 < x) (b : x < 1)
    (e : w x = x) (hy : UnitPt y) : w y = y := by
  apply le_antisymm _ (h.above hy)
  rcases le_total y x with i|i
  · have j := h.bend hy.1 i b.le le_rfl
    unfold Chord at j
    rw [h.ends.2,e] at j
    apply le_of_mul_le_mul_left _ (sub_pos.mpr b)
    linarith only [j]
  have j := h.bend le_rfl a.le i hy.2
  unfold Chord at j
  rw [e] at j
  apply le_of_mul_le_mul_left _ a
  linarith only [j,mul_nonneg (sub_nonneg.mpr i) (h.into zero_pt).1]

theorem Arc.mix_inc (h : Arc w l) : Increasing (rowWeight w l) := by
  intro s t s0 st t1
  have i : UnitPt s := ⟨s0,st.trans t1⟩
  have j : UnitPt t := ⟨s0.trans st,t1⟩
  rcases s0.eq_or_lt with e|a
  · subst s
    simpa [rowWeight] using (h.wt j).1
  rcases t1.eq_or_lt with e|b
  · subst t
    simpa [rowWeight] using (h.wt i).2
  have u := st.trans_lt b
  have v := a.trans_le st
  simp only [rowWeight,ne_of_gt a,ne_of_gt v,u.ne,b.ne,↓reduceIte]
  by_cases eq : ∃ z, 0 < z ∧ z < 1 ∧ w z = z
  · obtain ⟨z,p,q,e⟩ := eq
    have f : ∀ ⦃s⦄, UnitPt s → w s = s := fun _ hv => h.fixed p q e hv
    have g := h.returns i
    have k := h.returns j
    rw [f (h.back i)] at g
    rw [f (h.back j)] at k
    simp [f i,f j,le_antisymm (h.below i) g,le_antisymm (h.below j) k]
  have is' : s < w s := (h.above i).lt_of_ne fun e => eq ⟨_,a,u,e.symm⟩
  have jt : t < w t := (h.above j).lt_of_ne fun e => eq ⟨_,v,b,e.symm⟩
  have l1 := h.below i
  have l2 := h.below j
  rw [div_le_div_iff₀ (sub_pos.mpr (l1.trans_lt is')) (sub_pos.mpr (l2.trans_lt jt))]
  have l3 := h.down s0 st t1
  rcases (h.back j).1.eq_or_lt with e|p
  · have g := h.bend le_rfl s0 st t1
    unfold Chord at g
    have d : l s = 0 := le_antisymm (l3.trans e.ge) (h.back i).1
    rw [d,← e]
    linarith only [g,mul_nonneg (sub_nonneg.mpr st) (h.into zero_pt).1]
  have g := h.bend (h.back i).1 l1 st t1
  have k := h.bend (h.back i).1 l3 l2 t1
  unfold Chord at g k
  rw [h.right j p] at k
  have ps : l s < s := by
    apply l1.lt_of_ne
    intro e
    have z := h.right i (e.symm ▸ a)
    rw [e] at z
    exact is'.ne z.symm
  have lt := ps.trans_le st
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr l2),
    mul_le_mul_of_nonneg_left k (sub_nonneg.mpr l1),
    mul_le_mul_of_nonneg_left (h.returns i)
      (mul_nonneg (sub_nonneg.mpr l2) (sub_nonneg.mpr lt.le))]

theorem Arc.knots (h : Arc w l) : Knots l w (rowWeight w l) where
  bounds := fun _ i => ⟨(h.back i).1,h.below i,h.above i,(h.into i).2⟩
  wt := fun _ i => h.wt i
  mean := fun _ i => h.mean i
  left := h.down
  right := h.up
  middle := h.mix_inc

theorem Arc.hits (h : Arc w l) : Touch w l (contactInterpolant w l) := by
  intro t i
  exact ⟨(h.knots.first i le_rfl).ge,(h.knots.last i le_rfl).ge⟩

theorem Arc.forced (h : Arc w l) (b : Separate 0 1 F) (i : Boundary F)
    (j : Touch w l F) : Under (contactInterpolant w l) F := by
  exact h.knots.under (fun _ a => b.1 a.1 a.2) (fun _ a => (j a).1) (fun _ a => (j a).2)
    (fun _ a => (i a).1) (fun _ a => (i a).2.2.1)

/-- No competitor is required to be symmetric, supermodular or even continuous. -/
theorem curve_principle (h : Arc w l) :
    Shaped (curveHull w l) ∧ Touch w l (curveHull w l) ∧
    ∀ ⦃F⦄, Separate 0 1 F → Boundary F → Touch w l F → Under (curveHull w l) F := by
  have c : Copula (contactInterpolant w l) := h.knots.copula
  refine ⟨c.hull_shaped,?_,fun _ b i j => c.hull_under (h.forced b i j) b⟩
  intro t a
  exact ⟨(h.hits a).1.trans (c.to_hull (h.back a) a),(h.hits a).2.trans (c.to_hull (h.into a) a)⟩

end CommonBounds
