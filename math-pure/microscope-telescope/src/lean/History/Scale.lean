module

public import History.Graded
public import History.Paths
public import History.Search

@[expose] public section

/-! A criterion with both quantifiers. The decision is uniform in the
model. Its converse uses one pair per mass that works at every depth. -/
namespace History
noncomputable section

variable {E : Type} [Lattice E] [OrderTop E] {d : Measure E} {p e : ℝ}
    (S : Baseline d) (T : Pair d p) {h n : ℕ}

def cutValue (p : ℝ) := ((1/6 + p^3) + (1/8 + p^2))/2

theorem scale_bound (hh : 2 ≤ h) :
    margin p ≤ |pool S T false true h (key h) - pool S T true true h (key h)| := by
  exact max_le (abs_nonneg _) (le_trans (by
    unfold residualCap
    linarith [pooled_gap S T hh]) (le_abs_self _))

theorem scale_decision (hh : 2 ≤ h) (ab : Bool) (z : ℝ)
    (err : |z - pool S T ab true h (key h)| < (1/24 - residualCap p)/2) :
    ((h:ℝ)-z > cutValue p ↔ ab = true) ∧ (h:ℝ)-z ≠ cutValue p := by
  obtain ⟨low,_,_,high⟩ := pooled_bounds S T hh
  unfold cutValue residualCap at *
  cases ab <;> simp only [abs_lt, Bool.false_eq_true, iff_false, iff_true] at * <;>
    constructor <;> linarith

theorem exact_gap (low : triple S.B.cuts = 1/6) (high : triple T.B.cuts = extremum p)
    (hh : 2 ≤ h) :
    pool S T false true h (key h) - pool S T true true h (key h) = margin p := by
  simp only [pool, Bool.false_eq_true, ite_false, ite_true, key_value _ hh, low, high,
    independent _ S.chart, independent _ T.chart, ← extreme_margin p]
  ring

theorem cross_pair {w : Weights} {t : ℝ} (law : Joint p t w)
    (m : Matching (axisWeight w p) label) (u v : Bool) :
    (planes m (axis_total law)).d (mark false u .z ⊓ mark true v .z) =
      sizeAt p u * sizeAt p v := by
  have h := box_mass w p allLevels allLevels (present u) (present v)
  rw [volume_rotate, volume_pair law, marginal_size, marginal_size, marginal_total] at h
  simp only [mark, show Row.z ≠ Row.ref by decide, ite_false, select_meet, select_rank]
  simpa [event,rectangle,allLevels,positiveMark] using h

/-- Mixed pair identities for the very same model in the converse. -/
def mixedRanks (d : Measure MarkSpace) (p : ℝ) : Prop :=
  ∀ u v : Bool, (∀ b : Bool,
    d.d (mark b u .x ⊓ mark b v .y) = sizeAt p u * sizeAt p v ∧
    d.d (mark b u .x ⊓ mark b v .z) = sizeAt p u * sizeAt p v ∧
    d.d (mark b u .y ⊓ mark b v .z) = sizeAt p u * sizeAt p v) ∧
    d.d (mark false u .z ⊓ mark true v .z) = sizeAt p u * sizeAt p v

theorem joint_example {t : ℝ} {w : Weights} (law : Joint p t w) (hp : 0 < p) (half : p ≤ 1/2) :
    ∃ (d : Measure MarkSpace) (S : Baseline d) (T : Pair d p),
      ((∀ b, (if b then S.A.cuts else S.B.cuts).u = mark b false ∧
        (if b then T.A.cuts else T.B.cuts).u = mark b true) ∧ mixedRanks d p) ∧
      triple S.B.cuts = 1/6 ∧ triple T.B.cuts = t := by
  let m := axisMatching law hp.le half
  refine ⟨_,gradedBase law m,gradedPair law m true,⟨?_,?_⟩,attained law hp.le half⟩
  · intro b
    cases b <;> exact ⟨rfl,rfl⟩
  · exact fun u v => ⟨fun b => mixed law m b u v,cross_pair law m u v⟩

theorem least_gap {p : ℝ} (hp : 0 < p) (half : p ≤ 1/2) :
    ∃ (d : Measure MarkSpace) (S : Baseline d) (T : Pair d p),
      ((∀ b, (if b then S.A.cuts else S.B.cuts).u = mark b false ∧
         (if b then T.A.cuts else T.B.cuts).u = mark b true) ∧ mixedRanks d p) ∧
      triple S.B.cuts = 1/6 ∧ triple T.B.cuts = extremum p ∧
      (∀ h : ℕ, 2 ≤ h →
        pool S T false true h (key h) - pool S T true true h (key h) = margin p) := by
  obtain ⟨w,law⟩ := mass_law hp.le half
  obtain ⟨d, S,T,links,low,high⟩ := joint_example law hp half
  exact ⟨d,S,T,links,low,high,fun _ hh => exact_gap S T low high hh⟩

/-- The same complete answer table can be supplied for either ordering,
including all synchronized choices, with error at most half the margin. -/
theorem common_table (low : triple S.B.cuts = 1/6) (high : triple T.B.cuts = extremum p)
    (hh : 2 ≤ h) :
    ∃ reply : Bool → Address → ℝ, ∀ (ab moved : Bool) (a : Address), valid h a →
      |reply moved a - pool S T ab moved h a| ≤ margin p/2 := by
  refine ⟨fun moved a => (pool S T true moved h a + pool S T false moved h a)/2, ?_⟩
  intro ab moved a ok
  have ge : 0 ≤ margin p := le_max_left _ _
  have bnd : |pool S T false moved h a - pool S T true moved h a| ≤ margin p := by
    cases moved
    · simpa [pool,add_comm] using ge
    · by_cases hit : a = key h
      · rw [hit, exact_gap S T low high hh, abs_of_nonneg ge]
      · simpa [pool,blind S.A S.B ok hit,blind T.A T.B ok hit] using ge
  rw [abs_le] at bnd ⊢
  cases ab <;> constructor <;> linarith

def decodable (p e : ℝ) (h : ℕ) : Prop :=
  ∃ decode : (Bool → Address → ℝ) → Bool,
    ∀ {E : Type} [Lattice E] [OrderTop E] {d : Measure E}
      (S : Baseline d) (T : Pair d p) (ab : Bool) (reply : Bool → Address → ℝ),
    (∀ moved a, valid h a → |reply moved a - pool S T ab moved h a| ≤ e) →
    decode reply = ab

theorem scale_iff (hp : 0 < p) (half : p ≤ 1/2) (he : 0 ≤ e) (hh : 2 ≤ h) :
    decodable p e h ↔ 2*e < 1/24 - residualCap p := by
  classical
  constructor
  · rintro ⟨decode,right⟩
    by_contra! bad
    have over : margin p/2 ≤ e := by
      have bound : margin p ≤ 2*e := max_le (by linarith) bad
      linarith
    obtain ⟨_,S,T,_,low,high,_⟩ := least_gap hp half
    obtain ⟨z,common⟩ := common_table S T low high hh
    have eq (b : Bool) := right S T b z fun r a ha => (common b r a ha).trans over
    exact Bool.false_ne_true ((eq false).symm.trans (eq true))
  · intro gap
    refine ⟨fun z => decide ((h:ℝ)-z true (key h) > cutValue p), ?_⟩
    intro E _ _ d S T ab z ok
    have err := ok true (key h) (key_valid hh)
    exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans
      (scale_decision S T hh ab (z true (key h)) (err.trans_lt (by linarith))).1)

theorem common_masks (low : triple S.B.cuts = 1/6) (high : triple T.B.cuts = extremum p)
    (hh : 2 ≤ h) :
    ∃ reply : Query n h → ℝ, ∀ (b : Fin n) (q : Query n h),
      |reply q - response S T q b| ≤ margin p/2 := by
  refine ⟨fun q => if q.address = key h then reference S T q - 1/24 + margin p/2
      else reference S T q, ?_⟩
  intro b q
  dsimp only
  have ge : 0 ≤ margin p := le_max_left _ _
  by_cases hit : q.address = key h
  · rw [ite_eq_left hit, abs_le]
    have diff := residual S T q b
    rw [hit] at diff
    cases mask : q.mask b <;>
      simp only [slot, mask, Bool.false_eq_true, ite_true, ite_false, key_value _ hh,
        independent _ S.chart, independent _ T.chart, low, high] at diff <;>
      constructor <;> linarith [extreme_margin p]
  · rw [ite_eq_right hit, no_signal S T q hit b, sub_self, abs_zero]
    linarith

theorem eighth_margin : margin (1/8) = 43/1536 ∧ cutValue (1/8) = 475/3072 := by
  norm_num [margin,residualCap,cutValue, max_def]

theorem cap_strict {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1/2) (pq : p < q) :
    residualCap p < residualCap q := by
  have pos : 0 < p*(1-p-q) + q*(1-q) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp (by linarith))
      (mul_pos (by linarith) (by linarith))
  unfold residualCap
  linarith [mul_pos (sub_pos.mpr pq) pos]

theorem critical_mass :
    ∃ r : ℝ, 233/1000 < r ∧ r < 234/1000 ∧ residualCap r = 1/24 ∧
    ∀ p : ℝ, 0 < p → p ≤ 1/2 →
      (residualCap p = 1/24 ↔ p = r) ∧ (∀ h, 2 ≤ h → (decodable p 0 h ↔ p < r)) := by
  have cont : Continuous residualCap :=
    (continuous_id.pow 2).mul (continuous_const.sub continuous_id)
  have between : (1:ℝ)/24 ∈ Set.Ioo (residualCap (233/1000)) (residualCap (234/1000)) := by
    norm_num [residualCap]
  obtain ⟨r,⟨a,b⟩,val⟩ := intermediate_value_Ioo (by norm_num) cont.continuousOn between
  refine ⟨r,a,b,val,?_⟩
  intro p hp half
  have first : p < r → residualCap p < 1/24 := fun lt =>
    (cap_strict hp.le (by linarith) lt).trans_eq val
  have last : r < p → 1/24 < residualCap p := fun lt =>
    val.symm.trans_lt (cap_strict (by linarith) half lt)
  constructor
  · constructor
    · intro h
      rcases lt_trichotomy p r with lt|eq|gt
      · exact False.elim ((first lt).ne h)
      · exact eq
      · exact False.elim ((last gt).ne h.symm)
    · rintro rfl
      exact val
  · intro h hh
    rw [scale_iff hp half le_rfl hh]
    constructor
    · intro small
      rcases lt_trichotomy p r with lt|eq|gt
      · exact lt
      · rw [eq, val] at small
        linarith
      · linarith [last gt]
    · intro lt
      linarith [first lt]

end
end History
