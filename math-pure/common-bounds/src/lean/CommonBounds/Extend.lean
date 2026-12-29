module

public import CommonBounds.Curvature

/-! # A tangent extension on the entire square -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def extendedSlope (s : ℝ) (k p : ℝ → ℝ) := piecewiseJoin s k (fun x => k s+(x-s)*p s)
def extendedRate (s : ℝ) (p : ℝ → ℝ) := piecewiseJoin s p (fun _ => p s)
def extendedLevel (s : ℝ) (d k p : ℝ → ℝ) := piecewiseJoin s d (fun x => d s+2*(x-s)*k s+(x-s)^2*p s)

variable {r s t x y u a : ℝ} {d k p : ℝ → ℝ}

theorem Profile.extend (f : Profile r d k p) (h : 0 < s) (j : s < r) :
    Profile 1 (extendedLevel s d k p) (extendedSlope s k p) (extendedRate s p) := by
  have e : d s = d s+2*(s-s)*k s+(s-s)^2*p s := by ring
  have m : k s = k s+(s-s)*p s := by ring
  refine ⟨(ite_eq_left h.le).trans f.zero, f.start.trans_eq (ite_eq_left h.le).symm,
    ⟨join_cont f.level.1 (by fun_prop) e,?_⟩,
    ⟨join_cont f.slope.1 (by fun_prop) m,?_⟩,?_,?_⟩
  · intro x i _
    have iden : 2 * extendedSlope s k p x =
        piecewiseJoin s (fun t => 2*k t) (fun t => 2*(k s+(t-s)*p s)) x := by
      unfold extendedSlope piecewiseJoin
      split <;> rfl
    dsimp only
    rw [iden]
    refine join_deriv e (by rw [← m]) (fun z => f.level.2 i (z.trans_lt j)) ?_
    intro _
    have v := (hasDerivAt_id' x).sub_const s
    convert (((v.const_mul 2).mul_const (k s)).const_add (d s)).add
      ((v.pow 2).mul_const (p s)) using 1
    ring
  · intro x i _
    refine join_deriv (p:=p) (q:=fun _ => p s) m rfl (fun z => f.slope.2 i (z.trans_lt j)) ?_
    intro _
    simpa only [one_mul] using (((hasDerivAt_id' x).sub_const s).mul_const (p s)).const_add (k s)
  · intro x i _
    unfold extendedRate piecewiseJoin
    split
    · rename_i g
      exact f.nonneg i (g.trans_lt j)
    exact f.nonneg h j
  intro x y i l _
  unfold extendedRate piecewiseJoin
  split
  · rename_i g
    rw [ite_eq_left (l.trans g)]
    exact f.dec i l (g.trans_lt j)
  split
  · rename_i g
    exact f.dec i g j
  exact le_rfl

theorem Profile.above (f : Profile r d k p) (h : 0 < s)
    (e : x < r) : k x ≤ extendedSlope s k p x := by
  unfold extendedSlope piecewiseJoin
  split
  · exact le_rfl
  · rename_i g
    exact f.tangent h (le_of_not_ge g) e

theorem Profile.longer (f : Profile r d k p) (h : 0 < s) (j : s < r)
    (l : 0 ≤ x) (e : x < r) (b : x ≤ 1) :
    d x ≤ extendedLevel s d k p x := by
  have z := f.extend h j
  have diff : Smooth x (fun y => extendedLevel s d k p y - d y)
      (fun y => 2*extendedSlope s k p y - 2*k y) :=
    ⟨z.level.1.sub f.level.1,fun _ i v => (z.level.2 i (v.trans_le b)).sub
      (f.level.2 i (v.trans e))⟩
  have pos : ∀ ⦃y⦄, 0 < y → y < x → 0 ≤ 2*extendedSlope s k p y - 2*k y := by
    intro y i v
    linarith only [f.above h (v.trans e)]
  have out := diff.inc pos le_rfl l le_rfl
  rw [z.zero,f.zero,sub_zero] at out
  exact sub_nonneg.mp out

theorem early_slope (h : 0 < a) (u : a < 1) (g : 0 < r) :
    ∃ s, 0 < s ∧ s < r/4 ∧ 16/r^2 < coreRate a s := by
  have m := (rpow_zero_limit (sub_pos.mpr u)).const_mul (16/r^2)
  rw [mul_zero] at m
  have y : Tendsto (rateRatio a) (𝓝[>] 0) (𝓝 a) := by
    have w : Tendsto (rateRatio a) (𝓝[>] 0) (𝓝 (rateRatio a 0)) :=
      (ratio_p_cont h).continuousAt.continuousWithinAt
    rwa [ratio_p_zero h] at w
  obtain ⟨s,⟨i,e⟩,l⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show 0 < r/4 by positivity))).and (m.eventually_lt y h)).exists
  refine ⟨s,i,e,(lt_div_iff₀ i).mpr ?_⟩
  have z := mul_lt_mul_of_pos_left l (Real.rpow_pos_of_pos i a)
  rw [mul_left_comm, ← Real.rpow_add i, add_sub_cancel,Real.rpow_one] at z
  exact z

theorem Profile.outside (f : Profile r d k p) (h : 0 < s) (j : s < r/4)
    (v : 16/r^2 < p s) (e : r/2 ≤ x) :
    1 ≤ extendedLevel s d k p x := by
  have g : 0 < r := by linarith
  have t : s < r := by linarith
  have k0 := f.pos h.le t.le
  have d0 := f.surface.pos h.le t.le h.le t.le
  rw [fan_order le_rfl,sub_self,zero_mul,add_zero] at d0
  have b := (div_lt_iff₀ (sq_pos_of_pos g)).mp v
  have pp : 0 < p s := lt_trans (by positivity) v
  have w : (r/4)^2 ≤ (x-s)^2 := by nlinarith [show r/4 ≤ x-s by linarith]
  unfold extendedLevel piecewiseJoin
  rw [ite_eq_right (by linarith : ¬ x ≤ s)]
  linarith only [d0,b,mul_nonneg (show 0 ≤ 2*(x-s) by linarith) k0,
    mul_le_mul_of_nonneg_right w pp.le]

end CommonBounds
