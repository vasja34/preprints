module

public import CommonBounds.Curve

/-! # Convex diagonal ceilings, with no strictness at either endpoint -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

/-- The missing mass q(t) = t − δ(t) of a convex diagonal ceiling. -/
structure Tent (q : ℝ → ℝ) : Prop where
  bend : Bends 0 1 q
  pos : ∀ ⦃x⦄, UnitPt x → 0 ≤ q x
  cap : ∀ ⦃x⦄, UnitPt x → q x ≤ x
  edge : ∀ ⦃x⦄, UnitPt x → q x ≤ 1-x

def inputDiagonal (q : ℝ → ℝ) (t : ℝ) := t-q t
def reflected (q : ℝ → ℝ) (t : ℝ) := q (1-t)

def rightSet (q : ℝ → ℝ) (y : ℝ) := {z | z ∈ Icc y 1 ∧ z-q z ≤ y}
def leftSet (q : ℝ → ℝ) (y : ℝ) := {z | z ∈ Icc 0 y ∧ y ≤ z+q z}

def upperContact (q : ℝ → ℝ) (y : ℝ) := y+sSup (q '' rightSet q y)
def lowerContact (q : ℝ → ℝ) (y : ℝ) := y-sSup (q '' leftSet q y)

variable {q : ℝ → ℝ} {x y z a b : ℝ}

theorem Tent.bounds (h : Tent q) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    q y-q x ≤ y-x ∧ q x-q y ≤ y-x := by
  refine ⟨h.bend.lip (h.pos zero_pt) x0 xy y1 (h.cap ⟨x0.trans xy,y1⟩),?_⟩
  rcases (xy.trans y1).eq_or_lt with e|e
  · have m : x = y := by linarith
    simp [m]
  have i := h.bend x0 xy y1 le_rfl
  unfold Chord at i
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [i,mul_nonneg (sub_nonneg.mpr xy) (h.pos one_pt),
    mul_le_mul_of_nonneg_left (h.edge ⟨x0,xy.trans y1⟩) (sub_nonneg.mpr xy)]

theorem Tent.reverse (h : Tent q) : Tent (reflected q) where
  bend := by
    intro a b d a0 ab bd d1
    have e := h.bend (sub_nonneg.mpr d1) (sub_le_sub_left bd _)
      (sub_le_sub_left ab _) (sub_le_self _ a0)
    unfold Chord reflected at *
    linarith only [e]
  pos := fun _ u => h.pos u.reflect
  cap := by
    intro x e
    simpa only [reflected,sub_sub_cancel] using h.edge e.reflect
  edge := fun _ e => h.cap e.reflect

theorem Tent.continuous (h : Tent q) : ContinuousOn q (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε p
  refine ⟨ε,p,?_⟩
  intro s hs d
  rw [Real.dist_eq,abs_lt] at d ⊢
  rcases le_total s t with g|g
  · obtain ⟨a,b⟩ := h.bounds hs.1 g ht.2
    constructor <;> linarith
  obtain ⟨a,b⟩ := h.bounds ht.1 g hs.2
  constructor <;> linarith

theorem Tent.upper_max (h : Tent q) (hy : UnitPt y) :
    ∃ z, UnitPt z ∧ y ≤ z ∧ z-q z ≤ y ∧ upperContact q y = y+q z ∧
      ∀ ⦃t⦄, UnitPt t → y ≤ t → t-q t ≤ y → q t ≤ q z := by
  have a : ContinuousOn q (Icc y 1) := h.continuous.mono (Icc_subset_Icc_left hy.1)
  have b : IsClosed (rightSet q y) := isClosed_Icc.isClosed_le
    (continuousOn_id.sub a) continuousOn_const
  have c : IsCompact (rightSet q y) :=
    (isCompact_Icc (a := y) (b := (1:ℝ))).of_isClosed_subset b fun _ p => p.1
  have i : y ∈ rightSet q y := ⟨⟨le_rfl,hy.2⟩,sub_le_self _ (h.pos hy)⟩
  obtain ⟨t,m,e⟩ := c.exists_isMaxOn ⟨y,i⟩ (a.mono (fun _ p => p.1))
  refine ⟨t,⟨hy.1.trans m.1.1,m.1.2⟩,m.1.1,m.2,?_,fun _ u l r => e ⟨⟨l,u.2⟩,r⟩⟩
  unfold upperContact
  rw [show sSup (q '' rightSet q y) = q t from
    IsGreatest.csSup_eq ⟨⟨t,m,rfl⟩,by rintro _ ⟨u,k,rfl⟩; exact e k⟩]

theorem Tent.lower_max (h : Tent q) (hy : UnitPt y) :
    ∃ z, UnitPt z ∧ z ≤ y ∧ y ≤ z+q z ∧ lowerContact q y = y-q z ∧
      ∀ ⦃t⦄, UnitPt t → t ≤ y → y ≤ t+q t → q t ≤ q z := by
  have a : ContinuousOn q (Icc 0 y) := h.continuous.mono (Icc_subset_Icc_right hy.2)
  have b : IsClosed (leftSet q y) := isClosed_Icc.isClosed_le continuousOn_const
    (continuousOn_id.add a)
  have c : IsCompact (leftSet q y) :=
    (isCompact_Icc (a := (0:ℝ)) (b := y)).of_isClosed_subset b fun _ p => p.1
  have i : y ∈ leftSet q y := ⟨⟨hy.1,le_rfl⟩,le_add_of_nonneg_right (h.pos hy)⟩
  obtain ⟨t,m,e⟩ := c.exists_isMaxOn ⟨y,i⟩ (a.mono (fun _ p => p.1))
  refine ⟨t,⟨m.1.1,m.1.2.trans hy.2⟩,m.1.2,m.2,?_,fun _ u l r => e ⟨⟨u.1,l⟩,r⟩⟩
  unfold lowerContact
  rw [show sSup (q '' leftSet q y) = q t from
    IsGreatest.csSup_eq ⟨⟨t,m,rfl⟩,by rintro _ ⟨u,k,rfl⟩; exact e k⟩]

theorem Tent.stops (h : Tent q) (hy : UnitPt y) :
    0 ≤ lowerContact q y ∧ lowerContact q y ≤ y ∧ y ≤ upperContact q y ∧ upperContact q y ≤ 1 := by
  obtain ⟨z,hz,i,_,e,_⟩ := h.upper_max hy
  obtain ⟨t,ht,j,_,f,_⟩ := h.lower_max hy
  rw [e,f]
  exact ⟨by linarith [h.cap ht],sub_le_self _ (h.pos ht),le_add_of_nonneg_right (h.pos hz),
    by linarith [h.edge hz]⟩

theorem Tent.upper_unit (h : Tent q) (hy : UnitPt y) : UnitPt (upperContact q y) :=
  ⟨hy.1.trans (h.stops hy).2.2.1,(h.stops hy).2.2.2⟩

theorem Tent.lower_unit (h : Tent q) (hy : UnitPt y) : UnitPt (lowerContact q y) :=
  ⟨(h.stops hy).1,(h.stops hy).2.1.trans hy.2⟩

theorem Tent.adjoint (h : Tent q) (hx : UnitPt x) (hy : UnitPt y) :
    lowerContact q y ≤ x ↔ y ≤ upperContact q x := by
  obtain ⟨s,hs,xs,u,i,g⟩ := h.upper_max hx
  obtain ⟨t,ht,ty,v,j,k⟩ := h.lower_max hy
  rw [i,j]
  constructor
  · intro l
    rcases le_total x t with e|e
    · linarith only [l,g ht e (by linarith : t-q t ≤ x)]
    linarith only [v,l,(h.bounds ht.1 e hx.2).2,g hx le_rfl (sub_le_self _ (h.pos hx)),e]
  intro l
  rcases le_total s y with e|e
  · linarith only [l,k hs e (by linarith : y ≤ s+q s)]
  linarith only [u,l,(h.bounds hy.1 e hs.2).1,k hy le_rfl
    (le_add_of_nonneg_right (h.pos hy)),e]

theorem Tent.down (h : Tent q) : Increasing (lowerContact q) := by
  intro s t s0 st t1
  have hy : UnitPt t := ⟨s0.trans st,t1⟩
  exact (h.adjoint (h.lower_unit hy) ⟨s0,st.trans t1⟩).mpr
    (st.trans ((h.adjoint (h.lower_unit hy) hy).mp le_rfl))

theorem Tent.up (h : Tent q) : Increasing (upperContact q) := by
  intro s t s0 st t1
  have hx : UnitPt s := ⟨s0,st.trans t1⟩
  exact (h.adjoint ⟨s0.trans st,t1⟩ (h.upper_unit hx)).mp
    (((h.adjoint hx (h.upper_unit hx)).mpr le_rfl).trans st)

theorem Bends.weighted (h : Bends 0 1 q) (hx : UnitPt x) (hy : UnitPt y)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (sum : a+b = 1) :
    a*q x + b*q y ≤ q (a*x+b*y) := by
  have aux : ∀ ⦃s t p r⦄, UnitPt s → UnitPt t → s < t → 0 ≤ p → 0 ≤ r → p+r=1 →
      p*q s + r*q t ≤ q (p*s+r*t) := by
    intro s t p r h₁ h₂ st l i e
    have c : p*s+r*t-s = r*(t-s) := by linear_combination s*e
    have d : t-(p*s+r*t) = p*(t-s) := by linear_combination -t*e
    have m := h h₁.1 (sub_nonneg.mp ((mul_nonneg i (sub_nonneg.mpr st.le)).trans c.ge))
      (sub_nonneg.mp ((mul_nonneg l (sub_nonneg.mpr st.le)).trans d.ge)) h₂.2
    unfold Chord at m
    rw [c,d] at m
    apply le_of_mul_le_mul_left _ (sub_pos.mpr st)
    linarith only [m]
  rcases lt_trichotomy x y with e|e|e
  · exact aux hx hy e a0 b0 sum
  · rw [e,← add_mul,← add_mul,sum,one_mul,one_mul]
  rw [add_comm,add_comm (a*x)]
  exact aux hy hx e b0 a0 ((add_comm _ _).trans sum)

theorem Tent.interpolate (h : Tent q) (hx : UnitPt x) (hy : UnitPt y)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (sum : a+b = 1) :
    a*upperContact q x + b*upperContact q y ≤ upperContact q (a*x+b*y) := by
  obtain ⟨s,hs,l,u,i,_⟩ := h.upper_max hx
  obtain ⟨t,ht,r,v,j,_⟩ := h.upper_max hy
  have unit : ∀ ⦃x y⦄, UnitPt x → UnitPt y → UnitPt (a*x+b*y) := by
    intro x y k f
    refine ⟨add_nonneg (mul_nonneg a0 k.1) (mul_nonneg b0 f.1),?_⟩
    linarith only [sum,mul_le_mul_of_nonneg_left k.2 a0,mul_le_mul_of_nonneg_left f.2 b0]
  obtain ⟨z,_,_,_,k,g⟩ := h.upper_max (unit hx hy)
  have e := h.bend.weighted hs ht a0 b0 sum
  have n := g (unit hs ht) (add_le_add (mul_le_mul_of_nonneg_left l a0)
    (mul_le_mul_of_nonneg_left r b0)) (by
      linarith only [e,mul_le_mul_of_nonneg_left u a0,mul_le_mul_of_nonneg_left v b0])
  rw [i,j,k]
  linarith only [n,e]

theorem Tent.upper_bend (h : Tent q) : Bends 0 1 (upperContact q) := by
  intro s t u s0 st tu u1
  unfold Chord
  rcases (st.trans tu).eq_or_lt with e|e
  · have l : s = t := by linarith
    rw [← e,← l]; simp
  have p := sub_pos.mpr e
  have g := h.interpolate ⟨s0,e.le.trans u1⟩ ⟨s0.trans e.le,u1⟩
    (div_nonneg (sub_nonneg.mpr tu) p.le) (div_nonneg (sub_nonneg.mpr st) p.le)
    (by field_simp; ring)
  rw [show (u-t)/(u-s)*s + (t-s)/(u-s)*u = t by field_simp; ring] at g
  field_simp at g
  linarith only [g]

theorem Tent.inverse_at (h : Tent q) (hy : UnitPt y) (p : 0 < lowerContact q y) :
    upperContact q (lowerContact q y) = y := by
  have i := h.lower_unit hy
  have g := (h.adjoint i hy).mp le_rfl
  apply le_antisymm _ g
  by_contra! lt
  have e := hy.1.trans_lt lt
  let z := lowerContact q y*y/upperContact q (lowerContact q y)
  have a : 0 ≤ z := div_nonneg (mul_nonneg p.le hy.1) e.le
  have b : z < lowerContact q y := (div_lt_iff₀ e).mpr (mul_lt_mul_of_pos_left lt p)
  apply b.not_ge
  apply (h.adjoint ⟨a,b.le.trans i.2⟩ hy).mpr
  have k := h.upper_bend le_rfl a b.le i.2
  unfold Chord at k
  have m : z*upperContact q (lowerContact q y) = lowerContact q y*y := div_mul_cancel₀ _ e.ne'
  apply le_of_mul_le_mul_left _ p
  linarith only [k,m,mul_nonneg (sub_nonneg.mpr b.le) (h.upper_unit zero_pt).1]

end CommonBounds
