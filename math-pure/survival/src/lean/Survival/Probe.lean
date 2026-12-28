module

public import Survival.Pairs

@[expose] public section
noncomputable section
namespace Survival

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

/-- Forgetting the first three axes twice, before subtracting the projected lengths. -/
theorem projected_difference {V : Type*} [CompleteRankLattice V] {X Y : V}
    (h : X ≤ Y) (A : V) :
    windowImage Y (X ⊔ A) = windowImage Y A - windowImage X A := by
  unfold windowImage
  rw [← sup_assoc, sup_eq_left.mpr h]
  ring

/-- Disagreement computed by inclusion and exclusion in a table with positive margins. -/
def disagree (x y both : ℝ) : ℝ := x + y - 2*both

/-- s is the source dimension and z the projected length divided by k. -/
def graphBit (s z : ℝ) : ℝ := disagree (s/8) (1/2) ((s-z)/16)

theorem graph_probability (s z : ℝ) : graphBit s z = 1/2+z/8 := by
  unfold graphBit disagree
  ring

theorem hidden_choice (sx sy x y : ℝ) :
    (1-graphBit sx x + graphBit sy y)/2 = 1/2+(y-x)/16 := by
  rw [graph_probability,graph_probability]
  ring

theorem nested_probability (x y : ℝ) : disagree x y x = y-x := by
  unfold disagree
  ring

theorem paired_variance (d : ℝ) :
    (1-d)/2 * (2 : ℝ)^2 + d * (0 : ℝ)^2 + (1-d)/2 * (-2 : ℝ)^2 -
      ((1-d)/2 * 2 + d*0 + (1-d)/2 * (-2))^2 = 4*(1-d) := by ring

/-- Integer difference between cumulative readings in the exchanged pair. -/
def depthGap (h t k : ℕ) := shiftedLength h t k - shiftedLength h h k

theorem early_minus_late {h t : ℕ} (ht : t < h) (k : ℕ) :
    shiftedLength h t k = shiftedLength h h k + depthGap h t k := by
  unfold depthGap
  rw [shift_formula,shift_formula]
  omega

theorem gap_at_first {h t : ℕ} (ht : t < h) : depthGap h t (t+1) = 1 := by
  unfold depthGap
  rw [shift_formula,shift_formula]
  omega

theorem gap_at_peak {h t : ℕ} (ht : t < h) : depthGap h t h = h-t := by
  unfold depthGap
  rw [shift_formula,shift_formula]
  omega

theorem gap_bound {h t : ℕ} (ht : t < h) (k : ℕ) :
    h*depthGap h t k + shiftedLength h h k*(h-t) ≤ k*(h-t) := by
  by_cases hk : k ≤ h
  · rw [delay_zero hk,zero_mul,add_zero]
    by_cases hkt : k ≤ t
    · have a : depthGap h t k = 0 := by
        unfold depthGap
        rw [delay_zero hkt]
        omega
      rw [a,mul_zero]
      exact Nat.zero_le _
    have a : depthGap h t k = k-t := by
      unfold depthGap
      rw [shift_formula,shift_formula]
      omega
    rw [a]
    nlinarith [Nat.sub_add_cancel (show t ≤ k by omega),
      Nat.sub_add_cancel ht.le, Nat.mul_le_mul_right t hk]
  · have a : depthGap h t k ≤ h-t := by
      unfold depthGap
      rw [shift_formula,shift_formula]
      omega
    have b : h+shiftedLength h h k ≤ k := by rw [shift_formula]; omega
    calc
      _ ≤ h*(h-t) + shiftedLength h h k*(h-t) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left h a) _
      _ = (h+shiftedLength h h k)*(h-t) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b

def retain (h t k : ℕ) : ℝ :=
  (h:ℝ)*depthGap h t k / ((k:ℝ)*((h-t:ℕ):ℝ))

theorem retain_room {h t k : ℕ} (ht : t < h) (hk : 0 < k) :
    0 ≤ retain h t k ∧
    (shiftedLength h h k : ℝ)/k ≤ 1-retain h t k := by
  have H : (0 : ℝ) < ((h-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have K : (0 : ℝ) < k := by exact_mod_cast hk
  have s : (h:ℝ)*depthGap h t k + (shiftedLength h h k:ℝ)*((h-t:ℕ):ℝ)
      ≤ (k:ℝ)*((h-t:ℕ):ℝ) := by exact_mod_cast gap_bound ht k
  unfold retain
  constructor
  · positivity
  · field_simp
    linarith

theorem forced_bit {r b c w z : ℝ} (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : b+c ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1-r) :
    0 ≤ r ∧ 0 ≤ (1-r)*b+c*w*z ∧ r+((1-r)*b+c*w*z) ≤ 1 := by
  have t : 0 ≤ 1-r := by linarith
  have j : w*z ≤ 1-r := le_trans (by nlinarith : w*z ≤ z) hz'
  refine ⟨hr, by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left j hc,mul_le_mul_of_nonneg_right hc' t]

theorem simulate_depth {h t k : ℕ} (ht : t < h) (hk : 0 < k)
    (b c w a : ℝ) :
    retain h t k * (b+(1-a)*c*w*((h-t:ℕ):ℝ)/h) +
      ((1-retain h t k)*b + c*w*shiftedLength h h k/k) =
      b+c*w*mix a (shiftedLength h t k) (shiftedLength h h k)/k := by
  have H : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have D : (0 : ℝ) < ((h-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have K : (0 : ℝ) < k := by exact_mod_cast hk
  unfold retain mix
  rw [early_minus_late ht k,Nat.cast_add]
  field_simp
  ring

theorem joint_error {q : ℝ} (hq : 0 ≤ q) :
    q/(1+q) = (1-q/(1+q))*q := by
  field_simp
  ring

theorem node_weights {a k d : ℝ} (ha : 0 < a) (h1 : a < k) (h2 : k < d)
    (x y : ℝ) :
    0 ≤ a*(d-k)/(k*(d-a)) ∧ a*(d-k)/(k*(d-a)) ≤ 1 ∧
    (x*k+y)/k = a*(d-k)/(k*(d-a))*((x*a+y)/a) +
       (1-a*(d-k)/(k*(d-a)))*((x*d+y)/d) := by
  have hk := ha.trans h1
  have hd := hk.trans h2
  have h3 := sub_pos.mpr (h1.trans h2)
  have h4 := sub_pos.mpr h2
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_, ?_⟩
  · nlinarith
  · field_simp
    ring

theorem peak_unique {h t k : ℕ} (ht : t < h) (ht' : 0 < t) (hk : 0 < k)
    (ne : h ≠ k) : h * depthGap h t k < k*(h-t) := by
  rcases lt_or_gt_of_ne ne with j|j
  · have small : depthGap h t k ≤ h-t := by
      unfold depthGap
      rw [shift_formula,shift_formula]
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ small)
      (Nat.mul_lt_mul_of_pos_right j (Nat.sub_pos_of_lt ht))
  · by_cases u : k ≤ t
    · have a : depthGap h t k = 0 := by unfold depthGap; rw [delay_zero u]; omega
      rw [a,mul_zero]
      exact mul_pos hk (Nat.sub_pos_of_lt ht)
    have a : depthGap h t k = k-t := by
      unfold depthGap
      rw [shift_formula,shift_formula]
      omega
    rw [a]
    nlinarith [Nat.sub_add_cancel (show t ≤ k by omega),
      Nat.sub_add_cancel ht.le,Nat.mul_lt_mul_of_pos_right j ht']

theorem joint_minimax {q t : ℝ} (hq : 0 ≤ q) :
    q/(1+q) ≤ max t ((1-t)*q) := by
  rcases le_total (q/(1+q)) t with h|h
  · exact le_trans h (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    rw [joint_error hq]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

theorem height_row {t small large : ℕ} (h1 : t < small) (h2 : small ≤ large) :
    depthGap large t small = small-t := by
  unfold depthGap
  rw [shift_formula,shift_formula]
  omega

theorem positive_diagonal {t small large : ℕ} (h1 : t < small) (h2 : small < large) :
    depthGap small t large < depthGap large t large := by
  unfold depthGap
  rw [shift_formula,shift_formula,shift_formula,shift_formula]
  omega

theorem separation_scale {h : ℝ} (hh : 0 < h) (B l : ℝ) (hl : 0 < l) :
    let w := B/(h*l)
    2*w*(h-h/2)*l = B ∧ w*(3*h+h/2)*l = 7*B/2 ∧
    w*(3*h+2*(h/2))*l = 4*B := by
  dsimp
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem endpoint_weight {K t H : ℝ} (hK : 0 < K) (ht : K < t) (hH : t < H) :
    0 < (1-K/t)/(1-K/H) ∧ (1-K/t)/(1-K/H) < 1 := by
  have tp := hK.trans ht
  have Hp := tp.trans hH
  have d : 0 < 1-K/H := sub_pos.mpr ((div_lt_one Hp).mpr (ht.trans hH))
  have n : 0 < 1-K/t := sub_pos.mpr ((div_lt_one tp).mpr ht)
  refine ⟨div_pos n d,(div_lt_one d).mpr ?_⟩
  exact sub_lt_sub_left ((div_lt_div_iff₀ Hp tp).mpr (by nlinarith)) _

theorem patch_law {K t H : ℝ} (hK : 0 < K) (ht : K < t) (hH : t < H)
    (b c S V : ℝ) :
    let r := (1-K/t)/(1-K/H)
    b+c*S/t+(1-K/t)*V =
        r*(b+c*S/H+(1-K/H)*V)+(1-r)*(b+c*S/K) := by
  have tp := hK.trans ht
  have Hp := tp.trans hH
  have d : 0 < 1-K/H := sub_pos.mpr ((div_lt_one Hp).mpr (ht.trans hH))
  dsimp
  have sep : 0 < H-K := sub_pos.mpr (ht.trans hH)
  field_simp
  ring

theorem threshold_test {K : ℝ} (hK : 0 < K) (b c S : ℝ) :
    b+c*S/K ≤ 1 ↔ c*S ≤ K*(1-b) := by
  rw [← le_sub_iff_add_le',div_le_iff₀ hK,mul_comm (1-b)]

theorem outside_plateau {H k A B : ℝ} (hH : 0 < H) (hk : H < k) (h : B < A) :
    H/k*A+(1-H/k)*B < A := by
  have s : H/k < 1 := (div_lt_one (hH.trans hk)).mpr hk
  nlinarith [mul_pos (sub_pos.mpr s) (sub_pos.mpr h)]

/-- The old loop has coefficient p^t at depth k. Its image loses the first t layers. -/
def loopCarry (t k : ℕ) := k-t

theorem delay_from_loops (h t k : ℕ) :
    loopCarry t k = shiftedLength h t k + loopCarry t (k-h) := by
  rw [shift_formula]
  unfold loopCarry
  omega

/-- Disagreement probability of a projected loop, with an unused neutral law at zero. -/
def loopProbability (t k : ℕ) : ℝ :=
  1/2 + (loopCarry t k : ℝ)/(8*k)

theorem graph_from_loops (w : ℝ) (h t : ℕ) {k : ℕ} (hk : 0 < k) :
    let r := w/2
    let s := w*((k-h:ℕ):ℝ)/(2*k)
    r*loopProbability t k + s*(1-loopProbability t (k-h)) + (1-r-s)/2 =
      1/2+w*shiftedLength h t k/(16*k) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  dsimp
  unfold loopProbability
  rw [delay_from_loops h t k,Nat.cast_add]
  by_cases hp : 0 < k-h
  · have dp : (0:ℝ) < ((k-h:ℕ):ℝ) := by exact_mod_cast hp
    field_simp
    ring
  · have z : k-h=0 := by omega
    rw [z]
    simp [loopCarry]
    field_simp
    ring

theorem loop_choice {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (h : ℕ)
    {k : ℕ} (hk : 0 < k) :
    0 ≤ w/2 ∧ 0 ≤ w*((k-h:ℕ):ℝ)/(2*k) ∧ w/2+w*((k-h:ℕ):ℝ)/(2*k) ≤ 1 := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have sm : ((k-h:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k h
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left sm hw]

/-- Exact simulation by one bit with conditional output probabilities r and s. -/
def bitSimulation (u v : ℝ → ℝ) : Prop :=
  ∃ r s : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (1-u z)*r+u z*s=v z

theorem peak_laws_are_probabilities {w d z : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (hd : 0 < d) (hd' : d ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ z*w*d ∧ z*w*d ≤ 1 ∧ 0 ≤ 1/2+z*d/8 ∧ 1/2+z*d/8 ≤ 1 := by
  have c : z*w ≤ w := by nlinarith
  refine ⟨by positivity,?_,by positivity,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hd' (show 0 ≤ z*w by positivity)]
  · nlinarith

/-- d is the normalized peak delay gap and z the fraction on the early destination. -/
theorem joint_to_loop {w d : ℝ} (hw : 0 < w) (hd : 0 < d) :
    bitSimulation (fun z => z*w*d) (fun z => 1/2+z*d/8) ↔ 1/4 ≤ w := by
  constructor
  · rintro ⟨r,s,_,_,_,upper,all⟩
    have a := all 0 (by norm_num) (by norm_num)
    have b := all 1 (by norm_num) (by norm_num)
    norm_num at a
    rw [a] at b
    have bd : 0 ≤ w*d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left upper bd]
  · intro large
    refine ⟨1/2,1/2+1/(8*w),by norm_num,by norm_num,by positivity,?_,?_⟩
    · field_simp
      linarith
    · intro z _ _
      field_simp
      ring

theorem loop_cannot_simulate_joint {w d : ℝ} (hw : 0 < w) (hd : 0 < d) :
    ¬ bitSimulation (fun z => 1/2+z*d/8) (fun z => z*w*d) := by
  rintro ⟨r,s,hr,_,hs,_,all⟩
  have a := all 0 (by norm_num) (by norm_num)
  have b := all 1 (by norm_num) (by norm_num)
  have r0 : r = 0 := by linarith
  have s0 : s = 0 := by linarith
  rw [r0,s0] at b
  nlinarith [mul_pos hw hd]

end Survival
