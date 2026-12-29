module

public import CommonBounds.Reconstruct

/-! # Two endpoint readings per step, even when the readings are not monotone -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def accepts (H : Sheet) (ε z t : ℝ) : Prop :=
  z-t-H (z-t) z ≤ ε ∨ z-H z (z+t) ≤ ε

variable {H : Sheet} {q : ℝ → ℝ} {z ε t a b : ℝ}

theorem Compatible.long_passes (c : Compatible H ε q) (i : UnitPt z)
    (p : q z ≤ t) (r : t ≤ min z (1-z)) : accepts H ε z t := by
  have h := (convex_ceiling c.1).1
  have u := c.1.pos i
  have l := (le_min_iff.mp r).1
  have s := (le_min_iff.mp r).2
  rcases c.1.end_contact i with d|d
  · left
    have g := h.lip_x (sub_nonneg.mpr l) (sub_le_sub_left p z)
      (by linarith [i.2] : z-q z ≤ 1) i
    have f := c.2.1 (show UnitPt (z-t) from ⟨sub_nonneg.mpr l,by linarith [i.2]⟩) i
    unfold addOffset at f
    linarith
  right
  have g := h.mono_y i (add_nonneg i.1 u) (add_le_add_right p z)
    (by linarith : z+t ≤ 1)
  have f := c.2.1 i (show UnitPt (z+t) from ⟨by linarith [i.1],by linarith⟩)
  unfold addOffset at f
  linarith

theorem Compatible.short_pass (c : Compatible H ε q) (j : 0 ≤ ε) (i : UnitPt z)
    (l : 0 ≤ t) (r : t ≤ min z (1-z)) (f : accepts H ε z t) :
    q z ≤ t+upperRadius (2*ε) := by
  rcases le_or_gt (q z) t with p|p
  · exact p.trans (le_add_of_nonneg_right (by unfold upperRadius; positivity))
  have w : (q z-t)^2 ≤ (q z+2*(q z-t))*(2*ε) := by
    apply c.1.endpoint_loss i (by linarith) (by linarith)
    rcases f with u|u
    · left
      have g := c.2.2 (show UnitPt (z-t) from
        ⟨by linarith [(le_min_iff.mp r).1],by linarith [i.2]⟩) i
      unfold addOffset at g
      rw [show z-q z+(q z-t) = z-t by ring]
      linarith
    right
    have g := c.2.2 i (show UnitPt (z+t) from
      ⟨by linarith [i.1],by linarith [(le_min_iff.mp r).2]⟩)
    unfold addOffset at g
    rw [show z+q z-(q z-t) = z+t by ring]
    linarith
  have v : 0 ≤ 2*ε := by positivity
  have m := radius_le v (w.trans (mul_le_mul_of_nonneg_right
    (by linarith [c.1.cap i,c.1.edge i] : q z+2*(q z-t) ≤ 1/2+2*(q z-t)) v))
  linarith

def endpoints (H : Sheet) (ε z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,min z (1-z))
  | n+1 =>
    let p := endpoints H ε z n
    let m := (p.1+p.2)/2
    if z-m-H (z-m) z ≤ ε ∨ z-H z (z+m) ≤ ε then (p.1,m) else (m,p.2)

structure Bracket (H : Sheet) (q : ℝ → ℝ) (ε z : ℝ) (p : ℝ × ℝ) : Prop where
  left : 0 ≤ p.1
  order : p.1 ≤ p.2
  right : p.2 ≤ min z (1-z)
  below : p.1 ≤ q z
  passed : accepts H ε z p.2

theorem Compatible.bracket (c : Compatible H ε q) (i : UnitPt z) (n : ℕ) :
    Bracket H q ε z (endpoints H ε z n) ∧
    (endpoints H ε z n).2-(endpoints H ε z n).1 = min z (1-z)/(2:ℝ)^n := by
  induction n with
  | zero =>
    have v := le_min (c.1.cap i) (c.1.edge i)
    exact ⟨⟨le_rfl,(c.1.pos i).trans v,le_rfl,c.1.pos i,c.long_passes i v le_rfl⟩,by simp [endpoints]⟩
  | succ n ih =>
    obtain ⟨⟨u,s,w,e,p⟩,t⟩ := ih
    rw [endpoints,pow_succ,← div_div]
    dsimp only
    split
    · next d =>
        exact ⟨⟨u,by dsimp; linarith,by dsimp; linarith,e,d⟩,by dsimp; linarith⟩
    next d =>
      have f : ((endpoints H ε z n).1+(endpoints H ε z n).2)/2 ≤ q z :=
        le_of_not_ge (fun m => d (c.long_passes i m (by linarith)))
      exact ⟨⟨by dsimp; linarith,by dsimp; linarith,w,f,p⟩,by dsimp; linarith⟩

def meshWidth (z : ℝ) (n : ℕ) := min z (1-z)/(2:ℝ)^n

def decoded (H : Sheet) (ε : ℝ) (n : ℕ) (z : ℝ) :=
  z - (endpoints H ε z n).2 - (upperRadius (2*ε)-meshWidth z n)/2

theorem Compatible.search_interval (c : Compatible H ε q) (j : 0 ≤ ε) (i : UnitPt z)
    (n : ℕ) :
    (endpoints H ε z n).2 - meshWidth z n ≤ q z ∧
      q z ≤ (endpoints H ε z n).2 + upperRadius (2*ε) := by
  obtain ⟨b,e⟩ := c.bracket i n
  exact ⟨by unfold meshWidth; linarith [b.below],
    c.short_pass j i (b.left.trans b.order) b.right b.passed⟩

theorem Compatible.decode (c : Compatible H ε q) (j : 0 ≤ ε) (i : UnitPt z) (n : ℕ) :
    |decoded H ε n z - inputDiagonal q z| ≤ (upperRadius (2*ε)+meshWidth z n)/2 := by
  obtain ⟨p,r⟩ := c.search_interval j i n
  unfold decoded inputDiagonal
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem finite_queries (j : 0 ≤ ε) (n : ℕ) (u : 1/(2:ℝ)^n ≤ ε) :
    RecoversAt ε ((upperRadius (2*ε)+ε/2)/2) (fun H z => z-decoded H ε n z) := by
  intro H q c z i
  have s : meshWidth z n ≤ ε/2 := by
    have l : min z (1-z) ≤ 1/2 := by
      rcases le_total z (1-z) with e|e
      · linarith [min_le_left z (1-z)]
      linarith [min_le_right z (1-z)]
    unfold meshWidth
    apply le_trans (div_le_div_of_nonneg_right l (show 0 ≤ (2:ℝ)^n by positivity))
    linarith only [show (1:ℝ)/2/2^n = 1/2^n/2 by ring,u]
  have e : inputDiagonal (fun y => y-decoded H ε n y) z = decoded H ε n z := sub_sub_cancel _ _
  rw [e]
  exact (c.decode j i n).trans (by linarith)

theorem query_coefficient :
    Tendsto (fun ε => (upperRadius (2*ε)+ε/2)/2/√ε) (𝓝[>] 0) (𝓝 (1/2)) := by
  have f : Continuous (fun ε : ℝ => (2*√ε + √(4*ε+1) + √ε/2)/2) := by fun_prop
  have g : Tendsto (fun ε : ℝ => (2*√ε + √(4*ε+1) + √ε/2)/2) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (f.tendsto 0)
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with ε i
  have h : 0 < ε := i
  unfold upperRadius
  rw [show (2*ε)^2+2*ε/2 = ε*(4*ε+1) by ring,
    Real.sqrt_mul h.le,eq_div_iff (Real.sqrt_pos.mpr h).ne']
  linarith only [Real.sq_sqrt h.le]

theorem Tent.first_decode (h : Tent q) (i : UnitPt z) :
    decoded (commonBound q) 0 1 z =
      if q z ≤ min z (1-z)/2 then z-min z (1-z)/4 else z-3*min z (1-z)/4 := by
  have k : Compatible (commonBound q) 0 q :=
    ⟨h,fun _ _ _ _ => le_add_of_nonneg_right le_rfl,fun _ _ _ _ => le_add_of_nonneg_right le_rfl⟩
  have p := le_min i.1 (sub_nonneg.mpr i.2)
  have test : accepts (commonBound q) 0 z (min z (1-z)/2) ↔ q z ≤ min z (1-z)/2 := by
    constructor
    · intro f
      have r := k.short_pass le_rfl i (by linarith) (by linarith) f
      simpa [upperRadius] using r
    exact fun b => k.long_passes i b (by linarith)
  unfold accepts at test
  simp only [decoded,endpoints,meshWidth,zero_add,upperRadius,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,Real.sqrt_zero,pow_one,test]
  split <;> dsimp <;> ring

theorem one_step_not_convex :
    let f := decoded (commonBound quadraticGap) 0 1
    f (1/4) = 1/16 ∧ f (1/2) = 3/8 ∧ f (3/4) = 9/16 ∧
    (f (1/4)+f (3/4))/2 < f (1/2) ∧ ¬ Tent (fun z => z-f z) := by
  intro f
  have a : f (1/4) = 1/16 := by
    unfold f
    rw [quadratic_tent.first_decode (by constructor <;> norm_num)]
    norm_num [quadraticGap,min_def]
  have b : f (1/2) = 3/8 := by
    unfold f
    rw [quadratic_tent.first_decode (by constructor <;> norm_num)]
    norm_num [quadraticGap,min_def]
  have c : f (3/4) = 9/16 := by
    unfold f
    rw [quadratic_tent.first_decode (by constructor <;> norm_num)]
    norm_num [quadraticGap,min_def]
  refine ⟨a,b,c,by linarith,?_⟩
  intro g
  have v := g.bend (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 3/4) (by norm_num)
  unfold Chord at v
  linarith

end CommonBounds
