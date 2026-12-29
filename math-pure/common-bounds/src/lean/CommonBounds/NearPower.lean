module

public import CommonBounds.Extend

/-! # Input and comparison on a small strip -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

def localPower (p R t : ℝ) : ℝ := if t ≤ R then t^p else t
def Feasible (p R : ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, 0 ≤ x → x ≤ R → 2*x-1 ≤ x^p
def stripValue (p : ℝ) := clipMargins (affineSheet (coreLevel (powerIndex p)) (coreSlope (powerIndex p)))

structure StripData (p R b r : ℝ) : Prop where
  power : 1 < p
  endpt : R ≤ 1
  ok : Feasible p R
  small : 0 < b
  half : b ≤ 1/2
  slow : p*b^(p-1) ≤ 1
  radius : 0 < r
  fit : r ≤ 1
  inside : ∀ ⦃x⦄, 0 < x → x ≤ r → Good (powerIndex p) x
  track : ∀ ⦃x⦄, 0 ≤ x → x ≤ r → changePower (powerIndex p) x ≤ min R b

variable {R p b r s x y : ℝ} {B C : Sheet}

theorem door_power (i : 1 < p) (l : 0 ≤ x) : (changePower (powerIndex p) x)^p = x := by
  have g := zero_lt_one.trans i
  rw [changePower,← Real.rpow_mul l,show (1-powerIndex p)*p=1 by unfold powerIndex; field_simp; ring,Real.rpow_one]

theorem door_zero (i : 1 < p) : changePower (powerIndex p) 0 = 0 :=
  Real.zero_rpow (sub_pos.mpr (alpha_range i).2).ne'

theorem local_data (i : 1 < p) (j : 0 < R) (g : R ≤ 1) (ok : Feasible p R) :
    ∃ b r, StripData p R b r := by
  obtain ⟨b,b0,b1,k⟩ := choose_radius i
  have z := alpha_range i
  have l := (rpow_zero_limit (sub_pos.mpr z.2)).eventually (gt_mem_nhds (lt_min j b0))
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), Good (powerIndex p) t ∧ t ≤ 1 ∧ changePower (powerIndex p) t < min R b :=
    (good_small z.1 z.2).and ((eventually_mem_set.mpr
      (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).mono (fun _ e => e.2) |>.and l)
  obtain ⟨r,r0,jr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp w
  refine ⟨b,r,i,g,ok,b0,b1,k,r0,(jr ⟨r0,le_rfl⟩).2.1,fun _ e f => (jr ⟨e,f⟩).1,?_⟩
  intro x e f
  rcases e.eq_or_lt with m|m
  · rw [← m,door_zero i]
    exact (lt_min j b0).le
  exact (jr ⟨m,f⟩).2.2.le

theorem StripData.witness (f : StripData p R b r) :
    BelowDiag (localPower p R) (draw (truncated p b)) := by
  have k := truncated_track f.power f.small f.slow
  apply k.obeys
  · intro t e
    unfold localPower
    split
    · exact Real.rpow_le_rpow (le_min e.1 f.small.le) (min_le_left t b)
        (zero_le_one.trans f.power.le)
    exact (k.range e).2
  intro t e
  unfold localPower
  split
  · rename_i h
    exact f.ok e.1 h
  linarith [e.2]

theorem local_feasible (i : 1 < p) (j : 0 < R) (g : R ≤ 1) :
    (∃ C, BelowDiag (localPower p R) C) ↔ Feasible p R := by
  constructor
  · rintro ⟨F,u⟩ x e z
    have v : UnitPt x := ⟨e,z.trans g⟩
    have m := u.2 v
    rw [localPower,ite_eq_left z] at m
    linarith [u.1.lower v v]
  intro ok
  obtain ⟨b,r,f⟩ := local_data i j g ok
  exact ⟨_,f.witness⟩

theorem StripData.arm (f : StripData p R b r) :
    Arm r (changePower (powerIndex p)) (coreLevel (powerIndex p)) (coreSlope (powerIndex p)) := by
  have h := (alpha_range f.power).1
  refine ⟨f.fit,core_d_zero _,fun _ e u => (f.inside e u).1.wide,
    fun _ e u => (le_min_iff.mp (f.track e u)).1.trans f.endpt,?_,
    ⟨core_d_cont h,fun _ e u => (f.inside e u.le).1.diff h⟩⟩
  intro t e u
  rcases e.eq_or_lt with m|m
  · rw [← m,core_d_zero,core_k_zero h,mul_zero,add_zero]
  exact (f.inside m u).1.level

theorem StripData.meets (f : StripData p R b r) (c : Covers (BelowDiag (localPower p R)) B) :
    Meets B r (changePower (powerIndex p)) := by
  intro t e u
  have i := le_min_iff.mp (f.track e u)
  have z : UnitPt t := ⟨e,u.trans f.fit⟩
  have w : UnitPt (changePower (powerIndex p) t) := ⟨Real.rpow_nonneg e _,i.1.trans f.endpt⟩
  have a := (truncated_track f.power f.small f.slow).fills w z
    (show t ≤ truncated p b (changePower (powerIndex p) t) by
      rw [truncated,min_eq_left i.2,door_power f.power e])
  exact ⟨a.symm.trans_le (c f.witness.flip z w), a.symm.trans_le (c f.witness w z)⟩

theorem StripData.bound (f : StripData p R b r) (c : Covers (BelowDiag (localPower p R)) B)
    (h : Separate 0 1 B) (l : UnitPt x) (u : UnitPt y) (e : min x y ≤ r) :
    stripValue p x y ≤ B x y := by
  have q := c.clip f.witness zero_pt zero_pt
  rw [f.witness.1.zeroLeft zero_pt] at q
  have v := f.arm.outer (c.rises f.witness h) q (f.meets c.clip) l u (min_le_iff.mp e)
  exact v.trans (min_le_right _ _)

end CommonBounds
