module

public import CommonBounds.Stability

/-! # Keeping any prescribed local ceiling while increasing the distant coefficient -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {q : ℝ → ℝ} {a n h t : ℝ}

def trimGap (q : ℝ → ℝ) (h t : ℝ) := min (q t) h

theorem trim_larger (q : ℝ → ℝ) (h t : ℝ) :
    inputDiagonal q t ≤ inputDiagonal (trimGap q h) t :=
  sub_le_sub_left (min_le_left _ _) _

theorem Tent.trim_same (s : Tent q) (i : UnitPt t) (v : t ≤ h) :
    inputDiagonal (trimGap q h) t = inputDiagonal q t := by
  rw [inputDiagonal,trimGap,min_eq_left ((s.cap i).trans v),inputDiagonal]

theorem Slope.trim (s : Slope q a) (e : 0 < h) : Slope (trimGap q h) a where
  tent := by
    refine ⟨?_,fun _ i => le_min (s.tent.pos i) e.le,
      fun _ i => (min_le_left _ _).trans (s.tent.cap i),
      fun _ i => (min_le_left _ _).trans (s.tent.edge i)⟩
    intro x y z l i j r
    have m : Chord (fun _ => h) x y z := by unfold Chord; linarith
    exact (s.tent.bend l i j r).infimum m i j
  pos := s.pos
  lt := s.lt
  lower := fun t j => (s.lower j).trans (trim_larger q h t)

theorem Slope.large_coefficient (s : Slope q a) (a0 : 0 < a) (init : Initial q a)
    (w : criticalExponent a < n) (b : AtMost (residual q a) (fun t => t^n)) (M : ℝ) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ 1 ∧ Slope (trimGap q r) a ∧ Initial (trimGap q r) a ∧
      (∀ ⦃t⦄, 0 ≤ t → t ≤ r → inputDiagonal (trimGap q r) t = inputDiagonal q t) ∧
      (∀ t, inputDiagonal q t ≤ inputDiagonal (trimGap q r) t) ∧
      AtMost (residual (trimGap q r) a) (fun t => t^n) ∧
      0 < L ∧ M < L ∧ Tendsto (normalRatio (trimGap q r) a) (𝓝[>] 0) (𝓝 L) := by
  let z := (1-2*gammaSlope a)/2
  have zp : 0 < z := by unfold z; linarith [s.base.2]
  have zu : z ≤ 1 := by unfold z; linarith [s.base.1]
  have m := (rpow_zero_limit (show 0 < criticalExponent a-1 by linarith [s.crit.1])).const_mul M
  obtain ⟨t,⟨t0,t1⟩,u⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (m.eventually_lt_const (show M*0 < z by simpa using zp))).exists
  let r := z*t
  have r0 : 0 < r := mul_pos zp t0
  have rt : r ≤ t := mul_le_of_le_one_left t0.le zu
  have r1 := rt.trans t1
  have eq : ∀ ⦃x⦄, 0 ≤ x → x ≤ r → inputDiagonal (trimGap q r) x = inputDiagonal q x :=
    fun _ l d => s.tent.trim_same ⟨l,d.trans r1⟩ d
  have g : Initial (trimGap q r) a := by
    apply Tendsto.congr' _ init
    filter_upwards [Ioc_mem_nhdsGT r0] with x i
    rw [eq i.1.le i.2]
  have j : AtMost (residual (trimGap q r) a) (fun t => t^n) := by
    obtain ⟨K,R,k0,l,_,v⟩ := b
    refine ⟨K,min R r,k0,lt_min l r0,(min_le_right _ _).trans r1,?_⟩
    intro x e i
    have y := le_min_iff.mp i
    rw [residual,eq e.le y.2]
    exact v e y.1
  have p := s.trim r0
  obtain ⟨L,l0,l,upper⟩ := supercritical_limit p a0 w j
  refine ⟨r,L,r0,r1,p,g,@eq,trim_larger q r,j,l0,lt_of_lt_of_le ?_ (upper t0 t1),l⟩
  have i : UnitPt (t-r) := ⟨sub_nonneg.mpr rt,(sub_le_self _ r0.le).trans t1⟩
  have x : UnitPt t := ⟨t0.le,t1⟩
  have y := sub_le_self t r0.le
  obtain ⟨F,f,o⟩ := p.tent.attain i x y (by
    intro v _ _ _
    rw [sub_sub_cancel]
    exact min_le_right _ _)
  have k := convex_ceiling p.tent
  have c := (o.ge.trans (k.2.1 f i x)).trans (k.1.mono_x i.1 y t1 x)
  rw [normalRatio,lt_div_iff₀ (Real.rpow_pos_of_pos t0 _),diagonalExcess]
  rw [Real.rpow_sub_one t0.ne',← mul_div_assoc,div_lt_iff₀ t0] at u
  change M*t^criticalExponent a < z*t at u
  unfold r z at c
  unfold z at u
  linarith only [c,u]

end CommonBounds
