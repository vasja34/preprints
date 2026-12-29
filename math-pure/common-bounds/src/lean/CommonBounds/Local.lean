module

public import CommonBounds.FarCorner
public import CommonBounds.Rays

/-! # Exact local contacts and the initial slope -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def Initial (q : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 a)

structure PowerData (q : ℝ → ℝ) (a n c : ℝ) : Prop where
  tent : Tent q
  base : 0 ≤ a
  below : a < 1
  power : 1 < n
  coeff : 0 < c
  limit : Tendsto (fun t : ℝ => residual q a t/t^n) (𝓝[>] 0) (𝓝 c)

def rayExcess (q : ℝ → ℝ) (a x y t : ℝ) :=
  commonBound q (t*x) (t*y) - gammaSlope a*(t*x+t*y)

variable {q : ℝ → ℝ} {x y t r a n c : ℝ}

theorem Tent.diag_zero (h : Tent q) : inputDiagonal q 0 = 0 := by
  unfold inputDiagonal
  linarith only [h.pos zero_pt,h.cap zero_pt]

theorem Tent.diag_bounds (h : Tent q) (i : UnitPt t) : 0 ≤ inputDiagonal q t ∧ inputDiagonal q t ≤ t :=
  ⟨sub_nonneg.mpr (h.cap i),sub_le_self _ (h.pos i)⟩

theorem Tent.diag_ratio (h : Tent q) (i : 0 < x) (j : x ≤ y) (l : y ≤ 1) :
    inputDiagonal q x/x ≤ inputDiagonal q y/y := by
  have v := h.bend le_rfl i.le j l
  unfold Chord at v
  apply (div_le_div_iff₀ i (i.trans_le j)).mpr
  unfold inputDiagonal
  linarith only [v,mul_nonneg (sub_nonneg.mpr j) (h.pos zero_pt)]

theorem Tent.has_initial (h : Tent q) : ∃ a, Initial q a ∧ 0 ≤ a ∧ a ≤ 1 := by
  let S := (fun t => inputDiagonal q t/t) '' Ioc (0:ℝ) 1
  have w : S.Nonempty := ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩
  have l : ∀ z ∈ S, 0 ≤ z := by
    rintro _ ⟨t,⟨i,j⟩,rfl⟩
    exact div_nonneg (h.diag_bounds ⟨i.le,j⟩).1 i.le
  have b : BddBelow S := ⟨0,l⟩
  have z : ∀ ⦃u⦄, 0 < u → u ≤ 1 → sInf S ≤ inputDiagonal q u/u :=
    fun u i j => csInf_le b ⟨u,⟨i,j⟩,rfl⟩
  refine ⟨sInf S,tendsto_order.mpr ⟨?_,?_⟩,le_csInf w l,?_⟩
  · intro v i
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t j
    exact i.trans_le (z j.1 j.2)
  · intro v i
    obtain ⟨_,⟨t,⟨j,m⟩,rfl⟩,p⟩ := exists_lt_of_csInf_lt w i
    filter_upwards [Ioc_mem_nhdsGT j] with x e
    exact (h.diag_ratio e.1 e.2 m).trans_lt p
  simpa only [div_one] using (z zero_lt_one le_rfl).trans (by
    rw [div_one]
    exact (h.diag_bounds one_pt).2)

theorem Tent.initial_floor (h : Tent q) (l : Initial q a) (i : UnitPt x) :
    a*x ≤ inputDiagonal q x := by
  rcases i.1.eq_or_lt with e|e
  · rw [← e,mul_zero,h.diag_zero]
  apply (le_div_iff₀ e).mp
  apply le_of_tendsto l
  filter_upwards [Ioc_mem_nhdsGT e] with t j
  exact h.diag_ratio j.1 j.2 i.2

theorem Tent.symmetry (h : Tent q) (i : UnitPt x) (j : UnitPt y) :
    commonBound q x y = commonBound q y x := by
  have f := convex_ceiling h
  have s := f.2.2 f.1.flip (fun _ v _ _ u w => f.2.1 v.flip w u)
  exact le_antisymm (s i j) (s j i)

theorem Slope.on_wedge (s : Slope q a) (i : UnitPt x) (j : UnitPt y)
    (l : x ≤ a*y) : commonBound q x y = x := by
  have b := convex_ceiling s.tent
  have v := (s.at_contact b.2.1 j).2
  have w := (mul_le_of_le_one_left j.1 s.lt.le).trans j.2
  exact le_antisymm (b.1.le_x i j) (by linarith only [v,b.1.lip_x i.1 l w j])

theorem PowerData.initial (f : PowerData q a n c) : Initial q a := by
  have z := ((f.limit.mul (rpow_zero_limit (sub_pos.mpr f.power))).add_const a)
  rw [mul_zero,zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with x h
  have i : 0 < x := h
  have j := Real.rpow_pos_of_pos i n
  rw [Real.rpow_sub_one i.ne',residual]
  field_simp
  ring

theorem PowerData.slope (f : PowerData q a n c) : Slope q a :=
  ⟨f.tent,f.base,f.below,fun _ i => f.tent.initial_floor f.initial i⟩

theorem PowerData.band (f : PowerData q a n c) :
    SameOrder (residual q a) (fun t => t^n) := by
  have i := f.coeff
  have z := (f.limit.eventually (Ioo_mem_nhds (show c/2 < c by linarith)
    (show c < 2*c by linarith))).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))
  obtain ⟨r,d,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp z
  have a1 := (w ⟨d,le_rfl⟩).2.2
  exact ⟨⟨c/2,r,by positivity,d,a1,
    fun _ l j => (le_div_iff₀ (Real.rpow_pos_of_pos l _)).mp (w ⟨l,j⟩).1.1.le⟩,
    ⟨2*c,r,by positivity,d,a1,
    fun _ l j => (div_le_iff₀ (Real.rpow_pos_of_pos l _)).mp (w ⟨l,j⟩).1.2.le⟩⟩

theorem PowerData.small (f : PowerData q a n c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < inputDiagonal q t ∧ inputDiagonal q t < t ∧ t ≤ 1 := by
  have w : Tendsto (fun t => inputDiagonal q t/t) (𝓝[>] 0) (𝓝 a) := f.initial
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,w.eventually_lt_const f.below,
    f.limit.eventually_const_lt f.coeff] with t i j l
  have v := (div_lt_iff₀ i.1).mp j
  have p := (lt_div_iff₀ (Real.rpow_pos_of_pos i.1 n)).mp l
  unfold residual at p
  exact ⟨by linarith only [p,mul_nonneg f.base i.1.le],by linarith only [v],i.2⟩

theorem PowerData.hits (f : PowerData q a n c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < inputDiagonal q t ∧ inputDiagonal q t < t ∧ t ≤ 1 ∧
      inputDiagonal q t ≤ commonBound q (inputDiagonal q t) t ∧ inputDiagonal q t ≤ commonBound q t (inputDiagonal q t) := by
  obtain ⟨v,id0,b,v1⟩ := f.small.exists
  have z : 0 < q v := by unfold inputDiagonal at b; linarith
  have j : UnitPt v := ⟨by linarith,v1⟩
  filter_upwards [f.small,Ioc_mem_nhdsGT z] with t i l
  have m : UnitPt t := ⟨l.1.le,i.2.2⟩
  have d : UnitPt (inputDiagonal q t) := ⟨i.1.le,i.2.1.le.trans i.2.2⟩
  have w : ∀ ⦃u⦄, UnitPt u → inputDiagonal q t ≤ u → u ≤ t → q u ≤ t-inputDiagonal q t := by
    intro u h _ ut
    unfold inputDiagonal
    rw [sub_sub_cancel]
    by_contra! p
    have qt : q t < q v := by
      have o := i.1
      unfold inputDiagonal at o
      linarith [l.2]
    exact (lt_irrefl (q t)) (f.tent.between h j ut (l.2.trans (f.tent.cap j)) p qt)
  obtain ⟨F,g,e⟩ := f.tent.attain d m i.2.1.le w
  have t0 := (convex_ceiling f.tent).2.1
  exact ⟨i.1,i.2.1,i.2.2,e.ge.trans (t0 g d m),e.ge.trans (t0 g.flip m d)⟩

end CommonBounds
