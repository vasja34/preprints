module

public import History.MiddleBand

@[expose] public section

/-! Under the reversed normal pair conditioning, the restriction of
the middle band to the upper tail has strictly subproportional mass. -/
namespace History
noncomputable section
open MeasureTheory Set Real Filter
variable {Q φ : ℝ → ℝ} {a u : ℝ}

def strip (Q : ℝ → ℝ) (a x : ℝ) := Q (x-a) - Q (x+a)
def stripMass (Q φ : ℝ → ℝ) (a u : ℝ) :=
  ∫ x in Ioi u, φ x * strip Q a x

theorem strip_continuous (n : Normal Q φ) (a : ℝ) : Continuous (strip Q a) := by
  have hc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (n.deriv x).continuousAt
  exact (hc.comp (continuous_id.sub continuous_const)).sub (hc.comp (continuous_id.add continuous_const))

theorem strip_decreases (n : Normal Q φ) (ha : 0 < a) : StrictAntiOn (strip Q a) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0) (strip_continuous n a).continuousOn
  intro x hx
  have pos : 0 < x := interior_subset hx
  have hl := (n.deriv (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
  have hr := (n.deriv (x+a)).comp x ((hasDerivAt_id' x).add_const a)
  have hd : HasDerivAt (strip Q a) (-φ (x-a) * 1 - -φ (x+a) * 1) x := hl.sub hr
  rw [hd.deriv,mul_one,mul_one,sub_neg_eq_add]
  have strict : φ (x+a) < φ (x-a) := by
    rw [n.density (x+a),n.density (x-a)]
    apply mul_lt_mul_of_pos_left _ n.atZero
    rw [exp_lt_exp]
    nlinarith [mul_pos pos ha]
  linarith

theorem strip_integrable (n : Normal Q φ) (ha : 0 < a) (u : ℝ) :
    IntegrableOn (fun x => φ x * strip Q a x) (Ioi u) := by
  have dom : IntegrableOn (fun x => Q (u-a) * φ x) (Ioi u) := (n.integrable.const_mul _).integrableOn
  refine dom.mono' (n.integrable.aestronglyMeasurable.restrict.mul
    (strip_continuous n a).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := u))] with x hx
  have pos : 0 ≤ strip Q a x := sub_nonneg.mpr (n.anti (by linarith))
  have le : strip Q a x ≤ Q (u-a) :=
    (sub_le_self _ (n.pos _).le).trans (n.anti (by linarith [mem_Ioi.mp hx]))
  rw [norm_of_nonneg (mul_nonneg (density_pos n x).le pos), mul_comm (Q _)]
  exact mul_le_mul_of_nonneg_left le (density_pos n x).le

theorem cut_tail {f : ℝ → ℝ} {v : ℝ} (le : u ≤ v) (i : IntegrableOn f (Ioi u)) :
    (∫ x in Ioi u, f x) = (∫ x in Ioc u v, f x) + ∫ x in Ioi v, f x := by
  have h : Ioc u v ∪ Ioi v = Ioi u := by rw [Ioc_union_Ioi (le_max_right _ _),min_eq_left le]
  have sep : Disjoint (Ioc u v) (Ioi v) :=
    Set.disjoint_left.mpr fun _ a b => not_lt.mpr a.2 b
  exact (congrArg (fun s => ∫ x in s, f x) h.symm).trans
    (setIntegral_union sep measurableSet_Ioi (i.mono_set fun _ m => m.1)
      (i.mono_set (Ioi_subset_Ioi le)))

theorem strict_end (n : Normal Q φ) (ha : 0 < a) (hu : 0 < u) :
    stripMass Q φ a u < strip Q a u * Q u := by
  let v := u + 1
  have uv : u < v := by dsimp [v]; linarith
  have anti := strip_decreases n ha
  have a1 : ∀ x ∈ Ioc u v, φ x * strip Q a x ≤ strip Q a u * φ x := by
    intro x hx
    rw [mul_comm (strip _ _ _)]
    exact mul_le_mul_of_nonneg_left (anti hu (hu.trans hx.1) hx.1).le (density_pos n x).le
  have a2 : ∀ x ∈ Ioi v, φ x * strip Q a x ≤ strip Q a v * φ x := by
    intro x hx
    rw [mul_comm (strip _ _ _)]
    exact mul_le_mul_of_nonneg_left
      (anti (hu.trans uv) ((hu.trans uv).trans hx) hx).le (density_pos n x).le
  have b1 := setIntegral_mono_on ((strip_integrable n ha u).mono_set
    (show Ioc u v ⊆ Ioi u from fun _ hx => hx.1)) (n.integrable.const_mul _).integrableOn
      measurableSet_Ioc a1
  have b2 := setIntegral_mono_on (strip_integrable n ha v) (n.integrable.const_mul _).integrableOn
    measurableSet_Ioi a2
  have cut := cut_tail uv.le n.integrable.integrableOn
  rw [n.tail,n.tail] at cut
  rw [integral_const_mul] at b1
  rw [integral_const_mul,n.tail] at b2
  rw [stripMass,cut_tail uv.le (strip_integrable n ha _)]
  have strict := mul_lt_mul_of_pos_right (anti hu (hu.trans uv) uv) (n.pos v)
  linarith only [b1,b2,strict,congrArg (strip Q a u * ·) cut]

theorem strict_band (n : Normal Q φ) (centre : Q 0 = 1/2) (ha : 0 < a)
    (base : stripMass Q φ a 0 = 1/6) (hu : 0 < u) (smaller : Q u < 1/2) :
    stripMass Q φ a u < Q u/3 := by
  have anti := strip_decreases n ha
  have cmp : ∀ x ∈ Ioc 0 u, strip Q a u * φ x ≤ φ x * strip Q a x := by
    intro x hx
    rw [mul_comm (strip _ _ _)]
    exact mul_le_mul_of_nonneg_left (anti.antitoneOn hx.1 hu hx.2) (density_pos n x).le
  have lo := setIntegral_mono_on (n.integrable.const_mul _).integrableOn
    ((strip_integrable n ha 0).mono_set (show Ioc 0 u ⊆ Ioi 0 from fun _ hx => hx.1))
    measurableSet_Ioc cmp
  rw [integral_const_mul] at lo
  have cut := cut_tail hu.le n.integrable.integrableOn
  rw [n.tail, n.tail, centre] at cut
  rw [stripMass,cut_tail hu.le (strip_integrable n ha _)] at base
  by_contra! bad
  have hi := strict_end n ha hu
  have s : 1/3 < strip Q a u := by
    apply lt_of_mul_lt_mul_right _ (n.pos u).le
    linarith
  have pos : 0 < ∫ x in Ioc 0 u, φ x := by linarith
  unfold stripMass at bad
  linarith only [bad,base,lo,cut,mul_lt_mul_of_pos_right s pos]

theorem normal_obstruction (c : Calibrated) (n : Normal Q φ) (centre : Q 0 = 1/2)
    (ha : 0 < a) (base : stripMass Q φ a 0 = 1/6)
    (hu : 0 < u) (smaller : Q u < 1/2) (level : c.p = Q u) :
    stripMass Q φ a u <
      (fourMeasure c).d (secondCut true ⊓ (fourPair c true).B.cuts.u .x) -
      (fourMeasure c).d (secondCut false ⊓ (fourPair c true).B.cuts.u .x) := by
  rw [middle_third,level]
  exact strict_band n centre ha base hu smaller

end
end History
