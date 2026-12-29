module

public import CommonBounds.Tail

/-! # The family comes before the limit. A finite net of directions suffices. -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def Both (F L : Sheet) (u v e : ℝ) : Prop :=
  F u v ≤ L u v + u*e ∧ F v u ≤ L v u + u*e

variable {P : Sheet → Prop} {F L : Sheet} {s u v x y ε : ℝ}

theorem local_rays (p : Family P) (l : TailData L) (r : RayBelow P L) (a : UnitPt x)
    (e : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ⦃C⦄, P C → Both C L t (t*x) ε := by
  rcases a.1.eq_or_lt with h|h
  · subst x
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    intro C f
    have k := p.laws f
    have i : UnitPt t := ⟨ht.1.le,ht.2.le⟩
    unfold Both
    rw [mul_zero,k.zeroRight i,k.zeroLeft i]
    exact ⟨add_nonneg (l.nonneg i.1 le_rfl) (mul_nonneg i.1 e.le),
      add_nonneg (l.nonneg le_rfl i.1) (mul_nonneg i.1 e.le)⟩
  filter_upwards [r zero_lt_one h e,r h zero_lt_one e,self_mem_nhdsWithin] with t i j ht
  intro C f
  have q : 0 < t := ht
  have b := i f
  have d := j f
  rw [mul_one,mul_add,← l.scale q zero_le_one h.le,mul_one] at b
  rw [mul_one,mul_add,← l.scale q h.le zero_le_one,mul_one] at d
  exact ⟨b,d⟩

theorem shift_rays (l : TailData L) (c : Copula F) (a : UnitPt x) (b : UnitPt y)
    (i : UnitPt s) (t : Both F L s (s*x) (ε/2)) (k : |y-x| < ε/2) :
    Both F L s (s*y) ε := by
  have j : UnitPt (s*x) := ⟨mul_nonneg i.1 a.1,(mul_le_of_le_one_left a.1 i.2).trans a.2⟩
  have q : UnitPt (s*y) := ⟨mul_nonneg i.1 b.1,(mul_le_of_le_one_left b.1 i.2).trans b.2⟩
  have d := abs_lt.mp k
  rcases le_total (s*x) (s*y) with g|g
  · have e := mul_le_mul_of_nonneg_left d.2.le i.1
    constructor
    · linarith only [t.1,e,c.lip_y i j.1 g q.2,l.basics.mono_y j.1 g q.2 i.1 i.2]
    linarith only [t.2,e,c.lip_x j.1 g q.2 i,l.basics.mono_x j.1 g q.2 i.1 i.2]
  have e := mul_le_mul_of_nonneg_left d.1.le i.1
  have h := l.basics
  constructor
  · have w := (h.bend.2 i.1 i.2).lip (l.nonneg i.1 le_rfl) q.1 g j.2
      ((l.cap i.1 j.1).trans (min_le_right _ _))
    linarith only [t.1,e,c.mono_y i q.1 g j.2,w]
  have w := (h.bend.1 i.1 i.2).lip (l.nonneg le_rfl i.1) q.1 g j.2
    ((l.cap j.1 i.1).trans (min_le_left _ _))
  linarith only [t.2,e,c.mono_x q.1 g j.2 i,w]

theorem uniform_rays (p : Family P) (l : TailData L) (r : RayBelow P L) (e : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ⦃C⦄, P C → ∀ ⦃y⦄, UnitPt y → Both C L t (t*y) ε := by
  have d := half_pos e
  obtain ⟨N,a,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_nhds_subcover
    (fun x => Metric.ball x (ε/2)) (fun x _ => Metric.ball_mem_nhds x d)
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ N, ∀ ⦃C⦄, P C → Both C L t (t*x) (ε/2) :=
    N.eventually_all.mpr (fun x hx => local_rays p l r (a x hx) d)
  filter_upwards [u,Ioo_mem_nhdsGT zero_lt_one] with t i j
  intro C f y hy
  obtain ⟨x,hx,q⟩ := mem_iUnion₂.mp (b (show y ∈ Icc (0:ℝ) 1 from hy))
  apply shift_rays l (p.laws f) (a x hx) hy ⟨j.1.le,j.2.le⟩ (i x hx f)
  exact (Real.dist_eq y x) ▸ (Metric.mem_ball.mp q)

def GoodLine (P : Sheet → Prop) (L : Sheet) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 1 ≤ a+b ∧ Controls P L (fun v => a+b*v)

def lineCosts (P : Sheet → Prop) (L : Sheet) (v : ℝ) :=
  {w | ∃ a b, GoodLine P L a b ∧ w = a+b*v}

def tailRate (P : Sheet → Prop) (L : Sheet) (v : ℝ) := sInf (lineCosts P L v)

theorem slope_available (p : Family P) (l : TailData L) (r : RayBelow P L) (e : 0 < ε) :
    ∃ b, GoodLine P L ε b := by
  obtain ⟨z,hz,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (uniform_rays p l r e)
  have h : 0 < z := hz
  refine ⟨1+1/z,e.le,by positivity,by linarith [one_div_pos.mpr h],?_⟩
  intro C f a b b0 ba a1
  have ha : UnitPt a := ⟨b0.trans ba,a1⟩
  have hb : UnitPt b := ⟨b0,ba.trans a1⟩
  have c := p.laws f
  have t := mul_nonneg (show 0 ≤ 1+1/z by positivity) b0
  rcases lt_or_ge a z with q|q
  · rcases ha.1.eq_or_lt with i|i
    · subst a
      have w := le_antisymm ba b0
      subst b
      simp only [c.zeroLeft zero_pt,zero_mul,add_zero,and_self]
      exact l.nonneg le_rfl le_rfl
    have k : UnitPt (b/a) := ⟨div_nonneg b0 i.le,(div_le_iff₀ i).mpr (by linarith)⟩
    have g := j (show a ∈ Ioo 0 z from ⟨i,q⟩) f k
    rw [mul_div_cancel₀ b i.ne'] at g
    have m := mul_nonneg i.le t
    constructor
    · linarith only [g.1,m]
    linarith only [g.2,m]
  have k : b ≤ a*(ε+(1+1/z)*b) := by
    have u := mul_le_mul_of_nonneg_right q (add_nonneg e.le t)
    apply le_trans _ u
    field_simp
    nlinarith
  exact ⟨(c.le_y ha hb).trans (k.trans (le_add_of_nonneg_left (l.nonneg ha.1 b0))),
    (c.le_x hb ha).trans (k.trans (le_add_of_nonneg_left (l.nonneg b0 ha.1)))⟩

theorem GoodLine.floor {a b : ℝ} (g : GoodLine P L a b) (v0 : 0 ≤ v) : 0 ≤ a+b*v :=
  add_nonneg g.1 (mul_nonneg g.2.1 v0)

theorem GoodLine.rate_le {a b : ℝ} (g : GoodLine P L a b) (v0 : 0 ≤ v) :
    tailRate P L v ≤ a+b*v := by
  apply csInf_le _ (show a+b*v ∈ lineCosts P L v from ⟨a,b,g,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨x,y,i,rfl⟩
  exact i.floor v0

theorem min_line (p : Family P) (l : TailData L) (r : RayBelow P L)
    (g : ∀ a b, GoodLine P L a b → u ≤ a+b*v) : u ≤ tailRate P L v := by
  obtain ⟨b,i⟩ := slope_available p l r zero_lt_one
  apply le_csInf (show (lineCosts P L v).Nonempty from ⟨_,1,b,i,rfl⟩)
  rintro _ ⟨m,n,o,rfl⟩
  exact g m n o

theorem rate_modulus (p : Family P) (l : TailData L) (r : RayBelow P L) :
    Modulus (tailRate P L) where
  pos := fun _ a => min_line p l r (fun _ _ g => g.floor a.1)
  inc := by
    intro x y i j _
    apply min_line p l r
    intro a b g
    exact (g.rate_le i).trans (add_le_add_right (mul_le_mul_of_nonneg_left j g.2.1) _)
  bend := by
    intro x y z x0 xy yz _
    unfold Chord
    rcases (xy.trans yz).eq_or_lt with h|h
    · have e : x = y := by linarith
      rw [← h,← e]; simp
    rw [mul_comm (z-x),← div_le_iff₀ (sub_pos.mpr h)]
    apply min_line p l r
    intro a b g
    rw [div_le_iff₀ (sub_pos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left (g.rate_le x0) (sub_nonneg.mpr yz),
      mul_le_mul_of_nonneg_left (g.rate_le (x0.trans h.le)) (sub_nonneg.mpr xy)]
  endpt := min_line p l r (fun _ _ g => by simpa only [mul_one] using g.2.2.1)
  small := by
    apply tendsto_order.mpr
    constructor
    · intro t ht
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact ht.trans_le (min_line p l r (fun _ _ g => g.floor (le_of_lt hz)))
    intro t ht
    obtain ⟨b,i⟩ := slope_available p l r (half_pos ht)
    have g : Tendsto (fun z => t/2+b*z) (𝓝[>] 0) (𝓝 (t/2+b*0)) :=
      tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul b)
    filter_upwards [g.eventually_lt tendsto_const_nhds (by linarith : t/2+b*0 < t),
      self_mem_nhdsWithin] with z f hz
    exact (i.rate_le (le_of_lt hz)).trans_lt f

theorem rate_controls (p : Family P) (l : TailData L) (r : RayBelow P L) :
    Controls P L (tailRate P L) := by
  intro C f a b b0 ba a1
  rcases (b0.trans ba).eq_or_lt with t|i
  · subst a
    have eq := le_antisymm ba b0
    subst b
    simp only [(p.laws f).zeroLeft zero_pt,zero_mul,add_zero,and_self]
    exact l.nonneg le_rfl le_rfl
  constructor
  · rw [add_comm,← sub_le_iff_le_add,← div_le_iff₀' i]
    apply min_line p l r
    intro x y g
    rw [div_le_iff₀' i]
    linarith only [(g.2.2.2 f b0 ba a1).1]
  rw [add_comm,← sub_le_iff_le_add,← div_le_iff₀' i]
  apply min_line p l r
  intro x y g
  rw [div_le_iff₀' i]
  linarith only [(g.2.2.2 f b0 ba a1).2]

theorem common_tail (p : Family P) (l : TailData L) :
    RayBelow P L ↔ ∃ B, Shaped B ∧ Covers P B ∧ HasTail B L := by
  constructor
  · intro r
    have m := rate_modulus p l r
    exact ⟨tailExtension L (tailRate P L),fill_shaped l m,fill_covers p m (rate_controls p l r),tail_fill l m⟩
  rintro ⟨B,_,b,t⟩
  exact tail_necessary b t

end CommonBounds
