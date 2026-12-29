module

public import CommonBounds.Uniform
public import CommonBounds.Slopes
public import CommonBounds.Witness
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A sharp loss of order in a general common tail specification -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology

def powerIndex (p : ℝ) := (p-1)/p

def Near (P : Sheet → Prop) (L : Sheet) (p : ℝ) : Prop :=
  ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ R ≤ 1 ∧ ∀ ⦃C⦄, P C →
    ∀ ⦃x y⦄, 0 ≤ x → x ≤ R → 0 ≤ y → y ≤ R →
    C x y ≤ L x y + K*(max x y)^p

def One (F : Sheet) (G : Sheet) := G = F
def powerModulusBound (A b : ℝ) (t : ℝ) := A*t^b

variable {P : Sheet → Prop} {F L : Sheet} {x y u v p A b : ℝ}

theorem alpha_range (h : 1 < p) : 0 < powerIndex p ∧ powerIndex p < 1 := by
  have e := zero_lt_one.trans h
  exact ⟨div_pos (sub_pos.mpr h) e,(div_lt_iff₀ e).mpr (by linarith)⟩

theorem rpow_zero_limit (i : 0 < p) : Tendsto (fun x : ℝ => x^p) (𝓝[>] 0) (𝓝 0) := by
  have a := (Real.continuous_rpow_const i.le).tendsto 0
  rw [Real.zero_rpow i.ne'] at a
  exact tendsto_nhdsWithin_of_tendsto_nhds a

theorem rpow_level (i : 0 ≤ p) (r : ℝ) :
    Smooth r (fun x : ℝ => x^p) (fun t => p*t^(p-1)) :=
  ⟨Real.continuous_rpow_const i,fun _ l _ => Real.hasDerivAt_rpow_const (Or.inl l.ne')⟩

theorem rpow_bend (l : 0 ≤ b) (e : b ≤ 1) :
    Bends 0 1 (fun x : ℝ => x^b) := by
  apply (rpow_level l 1).bend
  intro x y i j _
  apply mul_le_mul_of_nonneg_left _ l
  rw [show b-1 = -(1-b) by ring,Real.rpow_neg i.le,Real.rpow_neg (i.le.trans j)]
  exact inv_anti₀ (Real.rpow_pos_of_pos i _)
    (Real.rpow_le_rpow i.le j (sub_nonneg.mpr e))

theorem power_modulus (a : 1 ≤ A) (h : 0 < b) (j : b ≤ 1) :
    Modulus (powerModulusBound A b) where
  pos := fun _ i => mul_nonneg (zero_le_one.trans a) (Real.rpow_nonneg i.1 _)
  inc := fun _ _ i q _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow i q h.le)
    (zero_le_one.trans a)
  bend := by
    intro x y z x0 xy yz z1
    have r := rpow_bend h.le j x0 xy yz z1
    unfold Chord powerModulusBound at *
    linarith only [mul_le_mul_of_nonneg_left r (zero_le_one.trans a)]
  endpt := by simpa only [powerModulusBound,Real.one_rpow,mul_one] using a
  small := by
    unfold powerModulusBound
    simpa only [mul_zero] using (rpow_zero_limit h).const_mul A

theorem Near.extend (f : Family P) (l : TailData L) (i : 1 < p) (g : Near P L p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ⦃C⦄, P C → ∀ ⦃x y⦄, UnitPt x → UnitPt y →
      C x y ≤ L x y + A*(max x y)^p := by
  obtain ⟨K,R,_,r,_,t⟩ := g
  let A := max (max 1 K) (1/R^p)
  have j : 1 ≤ A := le_max_of_le_left (le_max_left _ _)
  have m : K ≤ A := le_max_of_le_left (le_max_right _ _)
  refine ⟨A,j,?_⟩
  intro C e x y hx hy
  rcases le_total (max x y) R with b|b
  · exact (t e hx.1 ((le_max_left _ _).trans b) hy.1 ((le_max_right _ _).trans b)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right m
        (Real.rpow_nonneg (hx.1.trans (le_max_left _ _)) _)) _)
  have a := Real.rpow_pos_of_pos r p
  have c : 1 ≤ A*R^p := (div_le_iff₀ a).mp (le_max_right _ _)
  have z := Real.rpow_le_rpow r.le b (zero_le_one.trans i.le)
  exact ((f.laws e).le_x hx hy).trans (hx.2.trans (c.trans
    ((mul_le_mul_of_nonneg_left z (zero_le_one.trans j)).trans
      (le_add_of_nonneg_left (l.nonneg hx.1 hy.1)))))

theorem power_product (h : 1 < p) (i : 0 ≤ u) :
    u^p = u*(u^p)^powerIndex p := by
  rw [← Real.rpow_mul i,show p*powerIndex p = p-1 by
    have j := zero_lt_one.trans h; unfold powerIndex; field_simp]
  nth_rw 2 [← Real.rpow_one u]
  rw [← Real.rpow_add_of_nonneg i zero_le_one (sub_nonneg.mpr h.le)]
  ring_nf

theorem min_power (h : 1 < p) (a : 1 ≤ A) (i : 0 ≤ u) (j : 0 ≤ v)
    (small : x ≤ v) (fast : x ≤ y + A*u^p) (l : 0 ≤ y) :
    x ≤ y + u*powerModulusBound A (powerIndex p) v := by
  unfold powerModulusBound
  have g := (alpha_range h).1.le
  have r := zero_le_one.trans a
  rcases le_total (u^p) v with t|t
  · apply fast.trans
    apply add_le_add_right
    nth_rw 1 [power_product h i]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg i _) t g) r) i
  have b := zero_lt_one.trans h
  let z := v^(1/p)
  have z0 : 0 ≤ z := Real.rpow_nonneg j _
  have e : z^p = v := by
    unfold z
    rw [← Real.rpow_mul j,one_div_mul_cancel b.ne',Real.rpow_one]
  have m : z ≤ u := (Real.rpow_le_rpow_iff z0 i b).mp (e.le.trans t)
  have k := power_product h z0
  rw [e] at k
  apply small.trans
  apply le_trans _ (le_add_of_nonneg_left l)
  exact k.le.trans (mul_le_mul m (le_mul_of_one_le_left (Real.rpow_nonneg j _) a)
    (Real.rpow_nonneg j _) i)

theorem fill_rate (h : 0 < b) (a : 1 ≤ A) :
    Near (One (tailExtension L (powerModulusBound A b))) L (1+b) := by
  refine ⟨2*A,1,by linarith,zero_lt_one,le_rfl,?_⟩
  rintro C rfl x y hx _ hy _
  have r := zero_le_one.trans a
  have g (u v : ℝ) (v0 : 0 ≤ v) (i : u ≤ max x y) (j : v ≤ max x y) :
      u*powerModulusBound A b v ≤ max x y * (A*(max x y)^b) :=
    mul_le_mul i (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow v0 j h.le) r)
      (mul_nonneg r (Real.rpow_nonneg v0 _)) (hx.trans (le_max_left _ _))
  rw [Real.rpow_add_of_nonneg (hx.trans (le_max_left x y)) zero_le_one h.le,Real.rpow_one]
  apply le_trans (min_le_right _ (cushioned L (powerModulusBound A b) x y))
  unfold cushioned
  linarith only [g x y hy (le_max_left _ _) (le_max_right _ _),
    g y x hx (le_max_right _ _) (le_max_left _ _)]

theorem power_bound (f : Family P) (l : TailData L) (i : 1 < p) (g : Near P L p) :
    ∃ B, Shaped B ∧ Covers P B ∧ HasTail B L ∧ Under L B ∧ Near (One B) L (1+powerIndex p) := by
  obtain ⟨K,a,d⟩ := g.extend f l i
  have n := alpha_range i
  have m := power_modulus a n.1 n.2.le
  refine ⟨_,fill_shaped l m,fill_covers f m ?_,tail_fill l m,
    fun _ _ hx hy => base_le_fill l m hx hy,fill_rate n.1 a⟩
  intro C c u v v0 vu u1
  have hu : UnitPt u := ⟨v0.trans vu,u1⟩
  have hv : UnitPt v := ⟨v0,vu.trans u1⟩
  have t := d c hu hv
  have s := d c hv hu
  rw [max_eq_left vu] at t
  rw [max_eq_right vu] at s
  exact ⟨min_power i a hu.1 v0 ((f.laws c).le_y hu hv) t (l.nonneg hu.1 v0),
    min_power i a hu.1 v0 ((f.laws c).le_x hv hu) s (l.nonneg v0 hu.1)⟩

end CommonBounds
