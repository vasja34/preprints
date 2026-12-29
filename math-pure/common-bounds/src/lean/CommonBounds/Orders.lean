module

public import CommonBounds.Barrier

/-! # Residual power bounds and the transition at the critical exponent -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology

def AtLeast (f g : ℝ → ℝ) : Prop :=
  ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ R ≤ 1 ∧ ∀ ⦃t⦄, 0 < t → t ≤ R → A*g t ≤ f t

def AtMost (f g : ℝ → ℝ) : Prop :=
  ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ R ≤ 1 ∧ ∀ ⦃t⦄, 0 < t → t ≤ R → f t ≤ A*g t

def SameOrder (f g : ℝ → ℝ) := AtLeast f g ∧ AtMost f g

def residual (q : ℝ → ℝ) (a t : ℝ) := inputDiagonal q t-a*t
def diagonalExcess (q : ℝ → ℝ) (a t : ℝ) := commonBound q t t - 2*gammaSlope a*t

variable {a n p A c K R t : ℝ} {q f g : ℝ → ℝ}

theorem AtLeast.scale (h : AtLeast f (powerCombination p n 1 c)) (i : 0 < c) :
    AtLeast f (powerScale p n) := by
  obtain ⟨l,_,l0,_,v⟩ := scale_comparison p n i
  obtain ⟨a,r,b,d,j,k⟩ := h
  refine ⟨a*l,r,mul_pos b l0,d,j,?_⟩
  intro t y z
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (v y (z.trans j)).1 b.le).trans (k y z)

theorem AtMost.scale (h : AtMost f (powerCombination p n 1 c)) (i : 0 < c) :
    AtMost f (powerScale p n) := by
  obtain ⟨_,u,_,u0,v⟩ := scale_comparison p n i
  obtain ⟨a,r,b,d,j,k⟩ := h
  refine ⟨a*u,r,mul_pos b u0,d,j,?_⟩
  intro t y z
  rw [mul_assoc]
  exact (k y z).trans (mul_le_mul_of_nonneg_left (v y (z.trans j)).2 b.le)

theorem choose_small (s : Slope q a)
    (k : 0 < K) (r0 : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ trialLevel a (criticalExponent a) n A c R ≤ floorD a R ∧
      trialSlope a (criticalExponent a) n A c R ≤ (1+gammaSlope a)/2 ∧
      A*c*(1-a) ≤ K*(1-gammaSlope a) := by
  let p := criticalExponent a
  have m : Continuous (fun A => trialLevel a p n A c R) :=
    continuous_const.add (continuous_id'.mul continuous_const)
  have i : Continuous (fun A => trialSlope a p n A c R) :=
    continuous_const.add ((continuous_id'.div_const 2).mul continuous_const)
  have j : Continuous (fun A : ℝ => A*c*(1-a)) :=
    (continuous_id'.mul continuous_const).mul continuous_const
  have e : trialLevel a p n 0 c R < floorD a R := by
    rw [trialLevel,zero_mul,add_zero,floorD]
    exact lt_add_of_pos_right _ (mul_pos (by linarith [s.base.2]) (Real.rpow_pos_of_pos r0 _))
  have b : trialSlope a p n 0 c R < (1+gammaSlope a)/2 := by
    simp only [trialSlope,zero_div,zero_mul,add_zero]
    linarith [s.base.2]
  have z : 0*c*(1-a) < K*(1-gammaSlope a) := by
    rw [zero_mul,zero_mul]
    exact mul_pos k (by linarith [s.base.2])
  have v : ∀ᶠ A : ℝ in 𝓝[>] 0, 0 < A ∧ trialLevel a p n A c R ≤ floorD a R ∧
      trialSlope a p n A c R ≤ (1+gammaSlope a)/2 ∧ A*c*(1-a) ≤ K*(1-gammaSlope a) := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_nhdsWithin_of_tendsto_nhds (m.tendsto 0)).eventually_lt tendsto_const_nhds e,
      (tendsto_nhdsWithin_of_tendsto_nhds (i.tendsto 0)).eventually_lt tendsto_const_nhds b,
      (tendsto_nhdsWithin_of_tendsto_nhds (j.tendsto 0)).eventually_lt tendsto_const_nhds z]
      with A i₀ j₀ b₀ c₀
    exact ⟨i₀,j₀.le,b₀.le,c₀.le⟩
  exact v.exists

theorem Slope.displaced {b η r : ℝ} (s : Slope q a) (a0 : 0 < a) (n1 : 1 < n)
    (i : 0 < b) (l : r ≤ 1) (g : ∀ ⦃z⦄, 0 < z → z ≤ r → b*z^n ≤ residual q a z)
    (e : 0 < η) (hη : η ≤ b*a^n) (t0 : 0 < t) (tr : t ≤ r) :
    let v := a*t+η*t^n
    0 ≤ v ∧ v < t ∧ v ≤ commonBound q t v ∧ v ≤ commonBound q v t := by
  let v := a*t+η*t^n
  have u : UnitPt t := ⟨t0.le,tr.trans l⟩
  have k : a*t ≤ v := le_add_of_nonneg_right (mul_nonneg e.le (Real.rpow_nonneg t0.le _))
  have m : v < t := by
    have eq := g t0 tr
    unfold residual at eq
    have hlt : η < b := hη.trans_lt (mul_lt_of_lt_one_right i
      ((Real.rpow_le_self_of_le_one a0.le s.lt.le n1.le).trans_lt s.lt))
    unfold v
    linarith only [eq,show inputDiagonal q t ≤ t from sub_le_self _ (s.tent.pos u),
      mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos t0 n)]
  have hv : UnitPt v := ⟨(mul_nonneg a0.le t0.le).trans k,m.le.trans u.2⟩
  have h' : ∀ ⦃z⦄, UnitPt z → v ≤ z → z ≤ t → q z ≤ t-v := by
    intro z _ vz zt
    have z0 := (mul_pos a0 t0).trans_le (k.trans vz)
    have w := g z0 (zt.trans tr)
    unfold residual inputDiagonal at w
    have j' := Real.rpow_le_rpow (mul_pos a0 t0).le (k.trans vz) (zero_le_one.trans n1.le)
    rw [Real.mul_rpow a0.le t0.le] at j'
    unfold v
    linarith only [w,mul_le_mul_of_nonneg_left j' i.le,
      mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg t0.le n),
      mul_nonneg (sub_nonneg.mpr s.lt.le) (sub_nonneg.mpr zt)]
  obtain ⟨F,f,d⟩ := s.tent.attain hv u m.le h'
  have v' := (convex_ceiling s.tent).2.1
  exact ⟨hv.1,m,d.ge.trans (v' f.flip u hv),d.ge.trans (v' f hv u)⟩

theorem Slope.power_contact (s : Slope q a) (a0 : 0 < a) (n1 : 1 < n)
    (h : AtLeast (residual q a) (fun x => x^n)) :
    ∃ η R : ℝ, 0 < η ∧ 0 < R ∧ R ≤ 1 ∧ ∀ ⦃t⦄, 0 < t → t ≤ R →
      let v := a*t+η*t^n
      0 ≤ v ∧ v < t ∧ v ≤ commonBound q t v ∧ v ≤ commonBound q v t := by
  obtain ⟨b,r,i,j,l,g⟩ := h
  have e := mul_pos i (Real.rpow_pos_of_pos a0 n)
  exact ⟨_,r,e,j,l,fun _ t0 tr => s.displaced a0 n1 i l g e le_rfl t0 tr⟩

theorem Coeffs.lower (h : Coeffs (criticalExponent a) n c) (s : Slope q a) (a0 : 0 < a)
    (low : AtLeast (residual q a) (fun x => x^n)) :
    AtLeast (diagonalExcess q a) (powerScale (criticalExponent a) n) := by
  obtain ⟨η,r,i,j,l,g⟩ := s.power_contact a0 h.n1 low
  obtain ⟨k,k0,b,v,w⟩ := choose_small (n := n) (c := c) s i j
  have m := convex_ceiling s.tent
  apply AtLeast.scale _ h.c0
  refine ⟨k,r,k0,j,l,?_⟩
  intro x x0 xr
  unfold diagonalExcess
  rw [le_sub_iff_add_le',show 2*gammaSlope a*x+k*powerCombination (criticalExponent a) n 1 c x =
    trialLevel a (criticalExponent a) n k c x by rfl]
  have level := h.level a k r
  apply backward (k := trialSlope a (criticalExponent a) n k c) m.1 x0.le xr l level.1
    (b.trans (universal_floor s m.1 m.2.1 ⟨j.le,l⟩))
  intro t e tr
  have t0 := x0.trans e
  obtain ⟨u,o,q₁,q₂⟩ := g t0 tr.le
  refine ⟨a*t+η*t^n,u,o,q₁,q₂,level.2 t0 tr,?_⟩
  have y := s.trial_gap t0 n k c
  have p := (h.increasing (a := a) k0.le t0.le tr.le l).trans v
  have z := Real.rpow_nonneg t0.le n
  linarith only [y,mul_le_mul_of_nonneg_right w z,
    mul_le_mul_of_nonneg_left p (mul_nonneg i.le z)]

theorem Coeffs.upper (h : Coeffs (criticalExponent a) n c) (s : Slope q a) (n2 : 2 ≤ n)
    (high : AtMost (residual q a) (fun x => x^n)) :
    AtMost (diagonalExcess q a) (powerScale (criticalExponent a) n) := by
  obtain ⟨M,r,k,j,_,u⟩ := high
  obtain ⟨R,d,r0,rr,r1,d0,m,e⟩ := h.normalize s j M
  have f := h.reverse_profile s n2 d0.le r0 r1 e
  have step : ∀ ⦃x⦄, 0 ≤ x → x ≤ R →
      0 ≤ trialSlope a (criticalExponent a) n d c x ∧ trialSlope a (criticalExponent a) n d c x ≤ 1 ∧
      inputDiagonal q x ≤ trialLevel a (criticalExponent a) n d c x -
        (x-inputDiagonal q x)*trialSlope a (criticalExponent a) n d c x := by
    intro x x0 xr
    have hx : UnitPt x := ⟨x0,xr.trans r1⟩
    have l := h.trial_nonneg d0.le s.base.1 hx
    refine ⟨l,(h.increasing d0.le x0 xr r1).trans f.endK,?_⟩
    rcases x0.eq_or_lt with g|g
    · subst x
      have z := le_antisymm (s.tent.cap zero_pt) (s.tent.pos zero_pt)
      rw [inputDiagonal,z,trialLevel,basis_zero (by linarith [h.p2] : 0 < criticalExponent a)
        (zero_lt_one.trans h.n1)]
      simp
    have t := u g (xr.trans rr)
    unfold residual at t
    linarith only [s.trial_gap g n d c,t,mul_le_mul_of_nonneg_right m (Real.rpow_nonneg x0 n),
      mul_nonneg (sub_nonneg.mpr (s.lower hx)) l]
  apply AtMost.scale _ h.c0
  refine ⟨d,R,d0,r0,r1,?_⟩
  intro t t0 tr
  have w := reverse_upper s.tent f step ⟨t0.le,tr.trans r1⟩ tr
  unfold diagonalExcess
  unfold trialLevel at w
  linarith only [w]

theorem Slope.wedge_fast (s : Slope q a) (a0 : 0 < a) (n1 : 1 < n)
    (high : AtMost (residual q a) (fun x => x^n)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ⦃F⦄, BelowDiag (inputDiagonal q) F → ∀ ⦃x y⦄,
      UnitPt x → UnitPt y → x ≤ y → F x y ≤ wedge a x y + x*(K*y^(n-1)) := by
  obtain ⟨M,r,_,i,_,g⟩ := high
  have p := sub_pos.mpr n1
  let K := max 1 (max (M/a) (1/r^(n-1)))
  have k : 1 ≤ K := le_max_left _ _
  have l : M ≤ K*a := (div_le_iff₀ a0).mp (le_max_of_le_right (le_max_left _ _))
  have h : 1 ≤ K*r^(n-1) := (div_le_iff₀ (Real.rpow_pos_of_pos i _)).mp
    (le_max_of_le_right (le_max_right _ _))
  have k0 := zero_le_one.trans k
  refine ⟨K,k,?_⟩
  intro F f x y hx hy xy
  have y0 := Real.rpow_nonneg hy.1 (n-1)
  have top := f.1.le_x hx hy
  rcases le_total r y with d|d
  · have u := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow i.le d p.le) k0)
    exact top.trans ((le_mul_of_one_le_right hx.1 u).trans
      (le_add_of_nonneg_left (s.wedge_data.nonneg hx.1 hy.1)))
  simp only [wedge,clipMargins,min_eq_left xy]
  rcases le_total x (gammaSlope a*(x+y)) with t|t
  · rw [min_eq_left t]
    exact top.trans (le_add_of_nonneg_right (mul_nonneg hx.1 (mul_nonneg k0 y0)))
  rw [min_eq_right t]
  have b : a*y ≤ x := by
    linarith only [mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ 1+a),
      congrArg (fun z => (x+y)*z) s.gamma]
  rcases hy.1.eq_or_lt with e|e
  · subst y
    rw [Real.zero_rpow p.ne',mul_zero,mul_zero,add_zero]
    have z := le_antisymm xy hx.1
    rw [z,add_zero,mul_zero]
    exact (f.1.zeroLeft zero_pt).le
  have z := g e d
  simp only [residual] at z
  rw [show y^n = y*y^(n-1) by rw [Real.rpow_sub_one e.ne',mul_div_cancel₀ _ e.ne']] at z
  linarith only [z,(f.1.mono_x hx.1 xy hy.2 hy).trans (f.2 hy),
    congrArg (fun z => y*z) s.gamma,mul_le_mul_of_nonneg_left b s.base.1,
    mul_le_mul_of_nonneg_right l (mul_nonneg hy.1 y0),
    mul_le_mul_of_nonneg_right b (mul_nonneg k0 y0)]

theorem Slope.low_power (s : Slope q a) (a0 : 0 < a) (n1 : 1 < n) (n2 : n ≤ 2)
    (high : AtMost (residual q a) (fun x => x^n)) :
    AtMost (diagonalExcess q a) (powerScale (criticalExponent a) n) := by
  obtain ⟨M,u,w⟩ := s.wedge_fast a0 n1 high
  have m := power_modulus u (sub_pos.mpr n1) (by linarith)
  have i : Covers (BelowDiag (inputDiagonal q)) (cushioned (wedge a) (powerModulusBound M (n-1))) := by
    intro F f x y hx hy
    unfold cushioned powerModulusBound
    rcases le_total x y with e|e
    · exact (w f hx hy e).trans (le_add_of_nonneg_right (mul_nonneg hy.1 (m.pos hx)))
    have j := w f.flip hy hx e
    rw [show wedge a y x = wedge a x y by simp only [wedge,clipMargins,min_comm y x,add_comm y x]] at j
    unfold transposeSheet at j
    linarith only [j,mul_nonneg hx.1 (mul_nonneg (zero_le_one.trans u)
      (Real.rpow_nonneg hy.1 (n-1)))]
  refine ⟨2*M,1,by linarith,zero_lt_one,le_rfl,?_⟩
  intro x x0 x1
  have hx : UnitPt x := ⟨x0.le,x1⟩
  have j := s.tent.least_separate.2.2 (fill_surface s.wedge_data m).bend i hx hx
  have z := n2.trans_lt (s.critical_gt a0)
  rw [powerScale,ite_eq_right z.ne',min_eq_right z.le]
  have e : wedge a x x ≤ gammaSlope a*(x+x) := min_le_right _ _
  unfold diagonalExcess
  unfold cushioned powerModulusBound at j
  have v : x*x^(n-1) = x^n := by rw [Real.rpow_sub_one x0.ne',mul_div_cancel₀ _ x0.ne']
  linarith only [j,e,congrArg (fun u => M*u) v]

theorem critical_order (s : Slope q a) (a0 : 0 < a) (n1 : 1 < n)
    (band : SameOrder (residual q a) (fun t => t^n)) :
    SameOrder (diagonalExcess q a) (powerScale (criticalExponent a) n) := by
  obtain ⟨c,h⟩ := choose_coeffs (s.critical_gt a0) n1
  refine ⟨h.lower s a0 band.1,?_⟩
  rcases le_total 2 n with i|i
  · exact h.upper s i band.2
  exact s.low_power a0 n1 i band.2

end CommonBounds
