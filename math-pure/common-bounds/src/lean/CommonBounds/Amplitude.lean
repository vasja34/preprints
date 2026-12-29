module

public import CommonBounds.ReverseShape

/-! # The two contact slopes and the universal coefficient -/

@[expose] public section
noncomputable section
namespace CommonBounds

structure InteriorRoot (s : ℝ) : Prop where
  pos : 0 < s
  small : s < 1

def pivot (s : ℝ) := s/(1-s^2)
def joinSlope (s : ℝ) := s/(1+s)
def joinRate (s : ℝ) := (1-s)/(1+s)
def amplitude (s : ℝ) :=
  ((1-2*gammaSlope (s^2))*pivot s-joinSlope s)/(pivot s)^criticalExponent (s^2)
def powerLevel (s t : ℝ) := 2*gammaSlope (s^2)*t + amplitude s*t^criticalExponent (s^2)
def powerSlope (s t : ℝ) :=
  gammaSlope (s^2) + amplitude s * criticalExponent (s^2) * t^(criticalExponent (s^2)-1)/2
def powerRate (s t : ℝ) :=
  amplitude s * criticalExponent (s^2) * (criticalExponent (s^2)-1) * t^(criticalExponent (s^2)-1-1)/2

variable {s t r x y : ℝ}

theorem InteriorRoot.lt (g : InteriorRoot s) : s^2 < 1 := by nlinarith [g.pos,g.small]
theorem InteriorRoot.apex (g : InteriorRoot s) : 0 < pivot s :=
  div_pos g.pos (sub_pos.mpr g.lt)
theorem InteriorRoot.left (g : InteriorRoot s) : (1-s^2)*pivot s = s :=
  mul_div_cancel₀ _ (sub_pos.mpr g.lt).ne'
theorem InteriorRoot.exp (g : InteriorRoot s) : 2 < criticalExponent (s^2) :=
  (lt_div_iff₀ (sub_pos.mpr g.lt)).mpr (by nlinarith [g.pos])
theorem InteriorRoot.rate (g : InteriorRoot s) : 0 < joinRate s :=
  div_pos (sub_pos.mpr g.small) (by linarith [g.pos])
theorem InteriorRoot.mid (g : InteriorRoot s) : 0 < joinSlope s ∧ joinSlope s < 1 := by
  have d : 0 < 1+s := by linarith [g.pos]
  exact ⟨div_pos g.pos d,(div_lt_iff₀ d).mpr (by linarith)⟩

theorem InteriorRoot.amp (g : InteriorRoot s) : 0 < amplitude s := by
  apply div_pos _ (Real.rpow_pos_of_pos g.apex _)
  have i := sub_pos.mpr g.lt
  have p := g.pos
  have e : (1-2*gammaSlope (s^2))*pivot s-joinSlope s =
      s^2*(1-s)/((1+s^2)*(1+s)) := by
    unfold gammaSlope pivot joinSlope
    field_simp
    ring
  rw [e]
  have u := sub_pos.mpr g.small
  positivity

theorem InteriorRoot.at_level (g : InteriorRoot s) :
    powerLevel s (pivot s) = pivot s-joinSlope s := by
  rw [powerLevel,amplitude,div_mul_cancel₀ _ (Real.rpow_pos_of_pos g.apex _).ne']
  ring

theorem InteriorRoot.at_slope (g : InteriorRoot s) :
    powerSlope s (pivot s) = joinSlope s := by
  have r := g.apex
  have p := Real.rpow_pos_of_pos r (criticalExponent (s^2))
  rw [powerSlope,amplitude,Real.rpow_sub_one r.ne']
  have i := sub_pos.mpr g.lt
  have z := g.pos
  field_simp
  unfold criticalExponent gammaSlope pivot joinSlope
  field_simp
  ring

theorem InteriorRoot.at_rate (g : InteriorRoot s) :
    powerRate s (pivot s) = joinRate s := by
  have r := g.apex
  have p := Real.rpow_pos_of_pos r (criticalExponent (s^2))
  rw [powerRate,amplitude,Real.rpow_sub_one r.ne',Real.rpow_sub_one r.ne']
  have i := sub_pos.mpr g.lt
  have z := g.pos
  field_simp
  unfold criticalExponent gammaSlope pivot joinSlope joinRate
  field_simp
  ring

def outerLevel (s t : ℝ) := pivot s - joinSlope s + 2*(t-pivot s)*joinSlope s +
  (t-pivot s)^2*joinRate s
def outerSlope (s t : ℝ) := joinSlope s + (t-pivot s)*joinRate s
def matchedD (s : ℝ) := piecewiseJoin (pivot s) (powerLevel s) (outerLevel s)
def matchedK (s : ℝ) := piecewiseJoin (pivot s) (powerSlope s) (outerSlope s)
def matchedP (s : ℝ) := piecewiseJoin (pivot s) (powerRate s) (fun _ => joinRate s)
def comparisonLaw (s : ℝ) := backwardSheet (matchedD s) (matchedK s)
def scaledLaw (s h : ℝ) (x y : ℝ) := h*comparisonLaw s (x/h) (y/h)

theorem InteriorRoot.diff_d (g : InteriorRoot s) (R : ℝ) :
    Smooth R (matchedD s) (fun t => 2*matchedK s t) := by
  have a : Smooth R (powerLevel s) (fun t => 2*powerSlope s t) := by
    refine ⟨(continuous_id'.const_mul _).add
      ((Real.continuous_rpow_const (by linarith [g.exp] : 0 ≤ criticalExponent (s^2))).const_mul _),?_⟩
    intro t i _
    unfold powerLevel
    convert ((hasDerivAt_id' t).const_mul (2*gammaSlope (s^2))).add
      ((Real.hasDerivAt_rpow_const (p:=criticalExponent (s^2)) (Or.inl i.ne')).const_mul (amplitude s)) using 1
    unfold powerSlope
    ring
  have b : Smooth R (outerLevel s) (fun t => 2*outerSlope s t) := by
    refine ⟨by unfold outerLevel; fun_prop,?_⟩
    intro t _ _
    have v := (hasDerivAt_id' t).sub_const (pivot s)
    unfold outerLevel
    convert ((((v.const_mul 2).mul_const (joinSlope s)).const_add
      (pivot s-joinSlope s)).add ((v.pow 2).mul_const (joinRate s))) using 1
    unfold outerSlope
    ring
  exact a.join_level b (by rw [g.at_level,outerLevel];ring)
    (by rw [g.at_slope,outerSlope];ring)

theorem InteriorRoot.diff_k (g : InteriorRoot s) (R : ℝ) :
    Smooth R (matchedK s) (matchedP s) := by
  have a : Smooth R (powerSlope s) (powerRate s) := by
    have u := Real.continuous_rpow_const (show 0 ≤ criticalExponent (s^2)-1 by linarith [g.exp])
    refine ⟨continuous_const.add ((u.const_mul _).div_const _),?_⟩
    intro t i _
    unfold powerSlope
    convert (((Real.hasDerivAt_rpow_const (p:=criticalExponent (s^2)-1) (Or.inl i.ne')).const_mul
      (amplitude s*criticalExponent (s^2))).div_const 2).const_add (gammaSlope (s^2)) using 1
    unfold powerRate
    ring
  have b : Smooth R (outerSlope s) (fun _ => joinRate s) := by
    refine ⟨by unfold outerSlope; fun_prop,?_⟩
    intro t _ _
    unfold outerSlope
    simpa only [one_mul] using ((((hasDerivAt_id' t).sub_const (pivot s)).mul_const
      (joinRate s)).const_add (joinSlope s))
  exact a.join b (by rw [g.at_slope,outerSlope];ring) g.at_rate

theorem InteriorRoot.nonneg_rate (g : InteriorRoot s) (i : 0 < x) :
    0 ≤ powerRate s x := by
  have a := g.amp
  have b : 0 < criticalExponent (s^2) := by linarith [g.exp]
  have c : 0 < criticalExponent (s^2)-1 := by linarith [g.exp]
  unfold powerRate
  positivity

theorem InteriorRoot.inc_rate (g : InteriorRoot s) (i : 0 < x) (e : x ≤ y) :
    powerRate s x ≤ powerRate s y := by
  have a := g.amp
  have b : 0 < criticalExponent (s^2) := by linarith [g.exp]
  have c : 0 < criticalExponent (s^2)-1 := by linarith [g.exp]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow i.le e (by linarith [g.exp])) (by positivity)

theorem InteriorRoot.sep (g : InteriorRoot s) (R : ℝ) : Separate 0 R (comparisonLaw s) := by
  apply reverse_shape (g.diff_d R) (g.diff_k R)
  · intro t i _
    unfold matchedP piecewiseJoin
    split
    · exact g.nonneg_rate i
    exact g.rate.le
  intro x y i e _
  unfold matchedP piecewiseJoin
  split
  · rename_i u
    split
    · exact g.inc_rate i e
    rw [← g.at_rate]
    exact g.inc_rate i u
  rename_i v
  exact le_of_eq (ite_eq_right (fun w => v (e.trans w))).symm

theorem small_value (l : x ≤ y) (v : y ≤ pivot s) :
    comparisonLaw s x y = powerLevel s y-(y-x)*powerSlope s y := by
  rw [comparisonLaw,back_order l,matchedD,matchedK,piecewiseJoin,piecewiseJoin,ite_eq_left v,ite_eq_left v]

theorem large_value (l : x ≤ y) (v : pivot s < y) :
    comparisonLaw s x y = pivot s-joinSlope s+joinSlope s*(x+y-2*pivot s) +
      joinRate s*(x-pivot s)*(y-pivot s) := by
  rw [comparisonLaw,back_order l,matchedD,matchedK,piecewiseJoin,piecewiseJoin,ite_eq_right v.not_ge,
    ite_eq_right v.not_ge,outerLevel,outerSlope]
  ring

end CommonBounds
