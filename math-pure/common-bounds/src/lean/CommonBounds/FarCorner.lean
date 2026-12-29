module

public import CommonBounds.Orders

/-! # A coefficient that depends on the whole ceiling -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology Set

def normalRatio (q : ℝ → ℝ) (a t : ℝ) := diagonalExcess q a t / t^criticalExponent a

variable {q : ℝ → ℝ} {a x y t R n A : ℝ}

theorem Slope.scaled (s : Slope q a) (t0 : 0 < t) (t1 : t ≤ 1) :
    1-2*gammaSlope a ≤ normalRatio q a t := by
  have h := convex_ceiling s.tent
  have i := universal_floor s h.1 h.2.1 ⟨t0.le,t1⟩
  unfold normalRatio diagonalExcess
  rw [le_div_iff₀ (Real.rpow_pos_of_pos t0 _)]
  unfold floorD at i
  linarith

theorem Slope.normal_order (s : Slope q a) (x0 : 0 < x) (xy : x ≤ y) (y1 : y ≤ 1) :
    normalRatio q a y ≤ normalRatio q a x := by
  let p := criticalExponent a
  let K := normalRatio q a y
  let d (t : ℝ) := 2*gammaSlope a*t + K*t^p
  let k (t : ℝ) := gammaSlope a + K*p*t^(p-1)/2
  have pp : 0 ≤ p := by unfold p; linarith [s.crit.1]
  have f : Continuous d := (continuous_id'.const_mul _).add
    ((Real.continuous_rpow_const pp).const_mul _)
  have e : d y ≤ commonBound q y y := by
    unfold d K normalRatio diagonalExcess p
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (x0.trans_le xy) _).ne']
    linarith
  have g := convex_ceiling s.tent
  suffices h : d x ≤ commonBound q x x by
    change K ≤ diagonalExcess q a x / x^p
    rw [le_div_iff₀ (Real.rpow_pos_of_pos x0 _)]
    unfold diagonalExcess
    unfold d at h
    linarith
  apply backward (k := k) g.1 x0.le xy y1 f e
  intro t l r
  have t0 := x0.trans l
  obtain ⟨u,v⟩ := s.at_contact g.2.1 ⟨t0.le,r.le.trans y1⟩
  refine ⟨a*t,mul_nonneg s.pos t0.le,mul_lt_of_lt_one_left t0 s.lt,u,v,?_,?_⟩
  · convert ((hasDerivAt_id' t).const_mul (2*gammaSlope a)).add
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl t0.ne')).const_mul K) using 1
    unfold k
    ring
  have i : t*t^(p-1) = t^p := by rw [Real.rpow_sub_one t0.ne',mul_div_cancel₀ _ t0.ne']
  unfold d k
  rw [← i]
  have j : p*(1-a) = 2 := s.crit.2
  apply le_of_eq
  linear_combination t*s.gamma - (K*t*t^(p-1)/2)*j

theorem Slope.limit_of_bound (s : Slope q a)
    (u : AtMost (diagonalExcess q a) (fun t => t^criticalExponent a)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L) ∧
      ∀ ⦃t⦄, 0 < t → t ≤ 1 → normalRatio q a t ≤ L := by
  obtain ⟨M,r,_,r0,r1,b⟩ := u
  let S := normalRatio q a '' Ioc 0 1
  have ne : S.Nonempty := ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩
  have k : ∀ ⦃t⦄, 0 < t → t ≤ r → normalRatio q a t ≤ M := by
    intro t l i
    exact (div_le_iff₀ (Real.rpow_pos_of_pos l _)).mpr (b l i)
  have bound : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,⟨l,i⟩,rfl⟩
    rcases le_total t r with j|j
    · exact k l j
    exact (s.normal_order r0 j i).trans (k r0 le_rfl)
  have d : ∀ ⦃t⦄, 0 < t → t ≤ 1 → normalRatio q a t ≤ sSup S :=
    fun t i j => le_csSup bound ⟨t,⟨i,j⟩,rfl⟩
  refine ⟨sSup S,?_,tendsto_order.mpr ⟨?_,?_⟩,d⟩
  · linarith only [s.base.2,s.scaled zero_lt_one le_rfl,d zero_lt_one le_rfl]
  · intro v i
    obtain ⟨_,⟨t,⟨l,j⟩,rfl⟩,w⟩ := exists_lt_of_lt_csSup ne i
    filter_upwards [Ioc_mem_nhdsGT l] with y hy
    exact w.trans_le (s.normal_order hy.1 hy.2 j)
  intro v i
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
  exact (d hy.1 hy.2).trans_lt i

theorem supercritical_limit (s : Slope q a) (a0 : 0 < a) (k : criticalExponent a < n)
    (h : AtMost (residual q a) (fun t => t^n)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L) ∧
      ∀ ⦃t⦄, 0 < t → t ≤ 1 → normalRatio q a t ≤ L := by
  have i := s.critical_gt a0
  have m := i.trans k
  obtain ⟨c,b⟩ := choose_coeffs i (by linarith : 1 < n)
  apply s.limit_of_bound
  have e := b.upper s m.le h
  rwa [show powerScale (criticalExponent a) n = (fun t => t^criticalExponent a) by
    funext; rw [powerScale,ite_eq_right k.ne,min_eq_left k.le]] at e

def flatGap (R t : ℝ) := min (min (t/2) (R/2)) (1-t)

theorem flat_slope (h : 0 < R) : Slope (flatGap R) (1/2) where
  tent := by
    refine ⟨?_,?_,?_,fun _ _ => min_le_right _ _⟩
    · intro x y z _ i j _
      have u : Chord (fun t => t/2) x y z := by unfold Chord; linarith
      have v : Chord (fun _ => R/2) x y z := by unfold Chord; linarith
      have w : Chord (fun t => 1-t) x y z := by unfold Chord; linarith
      exact (u.infimum v i j).infimum w i j
    · intro t i
      exact le_min (le_min (by linarith [i.1]) (by linarith)) (by linarith [i.2])
    intro t i
    apply le_trans (min_le_left _ _)
    exact (min_le_left _ _).trans (by linarith [i.1])
  pos := by norm_num
  lt := by norm_num
  lower := by
    intro t _
    have g : flatGap R t ≤ t/2 := (min_le_left _ _).trans (min_le_left _ _)
    unfold inputDiagonal
    linarith

theorem flat_agrees (i : R ≤ 1/2) (j : t ≤ R) :
    inputDiagonal (flatGap R) t = t/2 := by
  rw [inputDiagonal,flatGap,min_eq_left (by linarith : t/2 ≤ R/2),
    min_eq_left (by linarith : t/2 ≤ 1-t)]
  ring

theorem flat_power : criticalExponent (1/2) = 4 := by norm_num [criticalExponent]

theorem flat_limit (r0 : 0 < R) (r1 : R ≤ 1/2) :
    ∃ L : ℝ, Tendsto (normalRatio (flatGap R) (1/2)) (𝓝[>] 0) (𝓝 L) ∧ 1/(96*R^3) ≤ L := by
  have s := flat_slope r0
  have a : AtMost (residual (flatGap R) (1/2)) (fun t => t^(5:ℝ)) := by
    refine ⟨1,R,zero_lt_one,r0,by linarith,?_⟩
    intro t l i
    rw [residual,flat_agrees r1 i]
    linarith only [Real.rpow_nonneg l.le (5:ℝ)]
  obtain ⟨L,_,b,i⟩ := supercritical_limit s (by norm_num) (by rw [flat_power]; norm_num) a
  have ht : UnitPt (2*R) := ⟨by linarith,by linarith⟩
  have hx : UnitPt (2*R-R/2) := ⟨by linarith,by linarith⟩
  obtain ⟨F,f,j⟩ := s.tent.attain hx ht (by linarith) (by
    intro z _ _ _
    have w : flatGap R z ≤ R/2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith)
  have m := convex_ceiling s.tent
  have k := (j.ge.trans (m.2.1 f hx ht)).trans (m.1.mono_x hx.1 (by linarith) ht.2 ht)
  refine ⟨L,b,le_trans ?_ (i (by positivity : 0 < 2*R) ht.2)⟩
  rw [normalRatio,flat_power,diagonalExcess,show gammaSlope (1/2) = 1/3 by norm_num [gammaSlope],
    show (2*R)^(4:ℝ) = (2*R)^4 by norm_cast]
  field_simp
  rw [mul_comm R (2:ℝ)]
  linarith only [k]

theorem nonlocal (M : ℝ) :
    ∃ R L : ℝ, 0 < R ∧ R ≤ 1/2 ∧ Slope (flatGap R) (1/2) ∧
      (∀ ⦃t⦄, 0 ≤ t → t ≤ R → inputDiagonal (flatGap R) t = t/2) ∧
      Tendsto (normalRatio (flatGap R) (1/2)) (𝓝[>] 0) (𝓝 L) ∧ M < L := by
  have g : Continuous (fun x : ℝ => M*(96*x^3)) :=
    ((continuous_id'.pow 3).const_mul _).const_mul _
  have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (g.tendsto 0)).eventually_lt
    tendsto_const_nhds (by norm_num : M*(96*(0:ℝ)^3) < 1)
  obtain ⟨r,i,j⟩ := (h.and (eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)))).exists
  have r0 : 0 < r := j.1
  obtain ⟨L,k,l⟩ := flat_limit r0 j.2
  exact ⟨r,L,r0,j.2,flat_slope r0,fun _ _ e => flat_agrees j.2 e,k,
    ((lt_div_iff₀ (by positivity : 0 < 96*r^3)).mpr i).trans_le l⟩

end CommonBounds
