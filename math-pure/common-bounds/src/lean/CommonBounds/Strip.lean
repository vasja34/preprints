module

public import CommonBounds.NearPower

/-! # One output attaining every optimum on a two-sided strip -/

@[expose] public section
noncomputable section
namespace CommonBounds

def extendedFan (a s : ℝ) := affineSheet (extendedLevel s (coreLevel a) (coreSlope a) (coreRate a))
  (extendedSlope s (coreSlope a) (coreRate a))

structure Cut (p R b r s : ℝ) : Prop extends StripData p R b r where
  pos : 0 < s
  early : s < r/4
  high : 16/r^2 < coreRate (powerIndex p) s

variable {R p b r s x y : ℝ} {B C : Sheet}

theorem Cut.lt (f : Cut p R b r s) : s < r := by linarith [f.early,f.radius]

theorem Cut.local_fit (f : Cut p R b r s) :
    Profile r (coreLevel (powerIndex p)) (coreSlope (powerIndex p)) (coreRate (powerIndex p)) :=
  fitted (alpha_range f.power).1 f.inside

theorem Cut.square (f : Cut p R b r s) : Surface 1 (extendedFan (powerIndex p) s) :=
  (f.local_fit.extend f.pos f.lt).surface

theorem Cut.reach (f : Cut p R b r s) (l : 0 ≤ x) (e : x < r) :
    x ≤ extendedFan (powerIndex p) s x (changePower (powerIndex p) x) := by
  have i : x ≤ changePower (powerIndex p) x := by
    rcases l.eq_or_lt with m|m
    · rw [← m,door_zero f.power]
    exact (f.arm.positive m e.le).le
  unfold extendedFan
  rw [fan_order i]
  refine (f.arm.level l e.le).symm.trans_le (add_le_add ?_ ?_)
  · exact f.local_fit.longer f.pos f.lt l e (e.le.trans f.fit)
  exact mul_le_mul_of_nonneg_left (f.local_fit.above f.pos e) (sub_nonneg.mpr i)

theorem Cut.ordered (f : Cut p R b r s) (c : BelowDiag (localPower p R) C)
    (l : 0 ≤ x) (e : x ≤ y) (u : y ≤ 1) : C x y ≤ extendedFan (powerIndex p) s x y := by
  have i : UnitPt x := ⟨l,e.trans u⟩
  have j : UnitPt y := ⟨l.trans e,u⟩
  have lo := c.1.le_x i j
  rcases le_or_gt (r/2) x with d|d
  · refine (lo.trans i.2).trans (le_trans ?_ (f.square.mono_y l e u l i.2))
    unfold extendedFan
    rw [fan_order le_rfl,sub_self,zero_mul,add_zero]
    exact f.local_fit.outside f.pos f.early f.high d
  have xr : x < r := by linarith [f.radius]
  have w := le_min_iff.mp (f.track l xr.le)
  have w1 := w.1.trans f.endpt
  have w0 : 0 ≤ changePower (powerIndex p) x := Real.rpow_nonneg l _
  rcases le_or_gt (changePower (powerIndex p) x) y with wy|wy
  · exact lo.trans ((f.reach l xr).trans (f.square.mono_y w0 wy u l i.2))
  have bnd := (c.1.mono_x l e u j).trans (c.2 j)
  rw [localPower,ite_eq_left (wy.le.trans w.1)] at bnd
  apply bnd.trans
  apply le_of_mul_le_mul_left _ (j.1.trans_lt wy)
  have k := Real.rpow_le_rpow j.1 wy.le (sub_nonneg.mpr f.power.le)
  have v : changePower (powerIndex p) x * y^p ≤ y*x := by
    calc
      _ = y * (changePower (powerIndex p) x * y^(p-1)) := by
        have m : y * y^(p-1) = y^p := by
          nth_rw 1 [← Real.rpow_one y]
          rw [← Real.rpow_add_of_nonneg j.1 zero_le_one (sub_nonneg.mpr f.power.le),
            show 1 + (p-1) = p by ring]
        rw [mul_left_comm y, m]
      _ ≤ y * (changePower (powerIndex p) x * (changePower (powerIndex p) x)^(p-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k w0) j.1
      _ = _ := by
        rw [show changePower (powerIndex p) x * (changePower (powerIndex p) x)^(p-1) = x by
            nth_rw 1 [← Real.rpow_one (changePower (powerIndex p) x)]
            rw [← Real.rpow_add_of_nonneg w0 zero_le_one (sub_nonneg.mpr f.power.le),
              show 1 + (p-1) = p by ring,door_power f.power l]]
  have q := f.square.bend.2 l i.2 le_rfl j.1 wy.le w1
  unfold Chord at q
  linarith only [v,q,mul_le_mul_of_nonneg_left (f.reach l xr) j.1,
    mul_nonneg (sub_nonneg.mpr wy.le) (f.square.pos l i.2 le_rfl zero_le_one)]

theorem Cut.dominates (f : Cut p R b r s) :
    Covers (BelowDiag (localPower p R)) (extendedFan (powerIndex p) s) := by
  intro F c u v i j
  rcases le_total u v with e|e
  · exact f.ordered c i.1 e j.2
  unfold extendedFan
  rw [fan_sym]
  exact f.ordered c.flip j.1 e i.2

theorem Cut.shaped (f : Cut p R b r s) : Shaped (clipMargins (extendedFan (powerIndex p) s)) := by
  apply f.square.shaped
  · intro t i
    exact (f.witness.1.oneRight i).symm.trans_le (f.dominates f.witness i one_pt)
  intro t i
  exact (f.witness.1.oneLeft i).symm.trans_le (f.dominates f.witness one_pt i)

theorem wide_value (p : ℝ) (i : min x y ≤ s) :
    clipMargins (extendedFan (powerIndex p) s) x y = stripValue p x y := by
  unfold stripValue clipMargins extendedFan affineSheet extendedLevel extendedSlope piecewiseJoin
  split
  · rename_i e
    rw [min_eq_left e] at i
    rw [ite_eq_left i,ite_eq_left i]
  · rename_i e
    rw [min_eq_right (le_of_not_ge e)] at i
    rw [ite_eq_left i,ite_eq_left i]

def OptimumStrip (p R s : ℝ) (B : Sheet) : Prop :=
  Shaped B ∧ Covers (BelowDiag (localPower p R)) B ∧
    (∀ ⦃x y⦄, UnitPt x → UnitPt y → min x y ≤ s → B x y = stripValue p x y) ∧
    ∀ ⦃D⦄, Separate 0 1 D → Covers (BelowDiag (localPower p R)) D →
    ∀ ⦃x y⦄, UnitPt x → UnitPt y → min x y ≤ s → B x y ≤ D x y

theorem power_strip (i : 1 < p) (j : 0 < R) (g : R ≤ 1) (ok : Feasible p R) :
    ∃ s, 0 < s ∧ s ≤ 1 ∧ OptimumStrip p R s (clipMargins (extendedFan (powerIndex p) s)) := by
  obtain ⟨b,r,f⟩ := local_data i j g ok
  obtain ⟨z,l,m,n⟩ := early_slope (alpha_range i).1 (alpha_range i).2 f.radius
  have k : Cut p R b r z := ⟨f,l,m,n⟩
  refine ⟨z,l,k.lt.le.trans f.fit,k.shaped,k.dominates.clip,fun _ _ _ _ => wide_value p,?_⟩
  intro D a c x y u v e
  rw [wide_value p e]
  exact k.bound c a u v (e.trans k.lt.le)

end CommonBounds
