module

public import CommonBounds.Diagonal
public import CommonBounds.Least

/-! # The exact reduction from a convex diagonal ceiling to one copula -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {q : ℝ → ℝ} {x y z t ε : ℝ} {C D B : Sheet}

theorem Tent.arc (h : Tent q) : Arc (upperContact q) (lowerContact q) where
  up := h.up
  down := h.down
  into := fun _ i => h.upper_unit i
  back := fun _ i => h.lower_unit i
  above := fun _ i => (h.stops i).2.2.1
  below := fun _ i => (h.stops i).2.1
  returns := fun _ i => (h.adjoint (h.lower_unit i) i).mp le_rfl
  right := fun _ i p => h.inverse_at i p
  bend := h.upper_bend

theorem Tent.other_inverse (h : Tent q) (hx : UnitPt x) (i : upperContact q x < 1) :
    lowerContact q (upperContact q x) = x := by
  have a := h.upper_unit hx
  have b := h.lower_unit a
  have p := (h.adjoint hx a).mpr le_rfl
  have m := h.arc.returns a
  have k := h.upper_bend b.1 p hx.2 le_rfl
  unfold Chord at k
  rw [h.arc.ends.2] at k
  refine le_antisymm p (le_of_mul_le_mul_left ?_ (sub_pos.mpr i))
  linarith only [k,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr hx.2)]

theorem Tent.between (h : Tent q) (hx : UnitPt x) (hy : UnitPt y) (xz : x ≤ z)
    (zy : z ≤ y) {p : ℝ} (l : p < q x) (r : p < q y) : p < q z := by
  rcases (xz.trans zy).eq_or_lt with e|a
  · rwa [show z = x by linarith]
  have c := h.bend hx.1 xz zy hy.2
  unfold Chord at c
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr a.le)
  rcases xz.eq_or_lt with e|e
  · subst z
    exact mul_lt_mul_of_pos_left l (sub_pos.mpr a)
  linarith only [c,mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr zy),
    mul_lt_mul_of_pos_left r (sub_pos.mpr e)]

theorem Tent.ramp (h : Tent q) (hx : UnitPt x) (hy : UnitPt y) (xy : x ≤ y)
    (bound : ∀ ⦃z⦄, UnitPt z → z ≤ y → q z ≤ y-x) :
    BelowDiag (inputDiagonal q) (draw (rampTrackValue x (y-x))) := by
  apply (ramp_track hx.1 (sub_nonneg.mpr xy)).obeys
  · intro z hz
    unfold rampTrackValue inputDiagonal
    rcases le_total z y with e|e
    · apply (min_le_right _ _).trans
      exact max_le (sub_nonneg.mpr (h.cap hz)) (by linarith only [bound hz e])
    apply (min_le_left _ _).trans
    linarith only [bound hy le_rfl,(h.bounds hy.1 e hz.2).1]
  intro z hz
  unfold inputDiagonal
  linarith only [h.edge hz]

/-- For a saturated contact at least one of the two ramp orientations works.
Failure on both sides would contradict concavity of the gap. -/
theorem Tent.attain (h : Tent q) (hx : UnitPt x) (hy : UnitPt y) (xy : x ≤ y)
    (bound : ∀ ⦃z⦄, UnitPt z → x ≤ z → z ≤ y → q z ≤ y-x) :
    ∃ F, BelowDiag (inputDiagonal q) F ∧ F x y = x := by
  by_cases l : ∀ ⦃z⦄, UnitPt z → z ≤ y → q z ≤ y-x
  · exact ⟨_,(h.ramp hx hy xy l).flip,ramp_hit hx hy xy⟩
  push Not at l
  obtain ⟨s,hs,sy,e⟩ := l
  have sx : s < x := lt_of_not_ge fun i => e.not_ge (bound hs i sy)
  have r : ∀ ⦃z⦄, UnitPt z → x ≤ z → q z ≤ y-x := by
    intro t ht xt
    by_contra! i
    exact (h.between hs ht sx.le xt e i).not_ge (bound hx le_rfl xy)
  have p : ∀ ⦃z⦄, UnitPt z → z ≤ 1-x → reflected q z ≤ (1-x)-(1-y) := by
    intro t ht l
    unfold reflected
    linarith only [r ht.reflect (by linarith)]
  have v := (h.reverse.ramp hy.reflect hx.reflect (sub_le_sub_left xy _) p).survival
  rw [show reflectedCeiling (inputDiagonal (reflected q)) = inputDiagonal q by
    funext u; unfold reflectedCeiling inputDiagonal reflected; rw [sub_sub_cancel]; ring] at v
  refine ⟨_,v,?_⟩
  unfold survivalTransform
  rw [ramp_hit hy.reflect hx.reflect (sub_le_sub_left xy _)]
  ring

theorem Tent.upper_hit (h : Tent q) (hx : UnitPt x) :
    ∃ F, BelowDiag (inputDiagonal q) F ∧ F x (upperContact q x) = x := by
  apply h.attain hx (h.upper_unit hx) (h.arc.above hx)
  intro t ht xt ty
  obtain ⟨s,_,_,_,e,g⟩ := h.upper_max hx
  by_contra! i
  exact (g ht xt (by linarith)).not_gt (by linarith)

theorem Tent.lower_hit (h : Tent q) (hy : UnitPt y) :
    ∃ F, BelowDiag (inputDiagonal q) F ∧ F (lowerContact q y) y = lowerContact q y := by
  apply h.attain (h.lower_unit hy) hy (h.arc.below hy)
  intro t ht xt ty
  obtain ⟨s,_,_,_,e,g⟩ := h.lower_max hy
  by_contra! i
  exact (g ht ty (by linarith)).not_gt (by linarith)

theorem diagonal_step (f : BelowDiag (inputDiagonal q) C) (hx : UnitPt x) (hy : UnitPt y)
    (xz : x ≤ z) (zy : z ≤ y) : C x y ≤ y-q z := by
  have hz : UnitPt z := ⟨hx.1.trans xz,zy.trans hy.2⟩
  have b := f.2 hz
  unfold inputDiagonal at b
  linarith only [b,f.1.mono_x hx.1 xz hz.2 hy,f.1.lip_y hz hz.1 zy hy.2]

def inputTop (q : ℝ → ℝ) (x y : ℝ) :=
  min x (max (lowerContact q y) (x+y-upperContact q x))

theorem Tent.obstacle (h : Tent q) (f : BelowDiag (inputDiagonal q) C) (hx : UnitPt x)
    (hy : UnitPt y) (xy : x ≤ y) : C x y ≤ inputTop q x y := by
  apply le_min (f.1.le_x hx hy)
  obtain ⟨s,hs,xs,_,i,_⟩ := h.upper_max hx
  obtain ⟨t,ht,ty,_,j,_⟩ := h.lower_max hy
  rw [i,j]
  rcases le_total x t with e|e
  · exact (diagonal_step f hx hy e ty).trans (le_max_left _ _)
  rcases le_total s y with g|g
  · apply le_trans _ (le_max_right _ _)
    linarith only [diagonal_step f hx hy xs g]
  by_contra! z
  have r := max_lt_iff.mp z
  have p := h.between ht hs e xs (p := y-C x y) (by linarith [r.1]) (by linarith [r.2])
  linarith only [p,diagonal_step f hx hy le_rfl xy]

theorem Tent.exact_top (h : Tent q) (hx : UnitPt x) (hy : UnitPt y) (xy : x ≤ y) :
    ∃ F, BelowDiag (inputDiagonal q) F ∧ F x y = inputTop q x y := by
  have step : ∀ ⦃F⦄, BelowDiag (inputDiagonal q) F → inputTop q x y ≤ F x y →
      ∃ D, BelowDiag (inputDiagonal q) D ∧ D x y = inputTop q x y :=
    fun F f b => ⟨F,f,le_antisymm (h.obstacle f hx hy xy) b⟩
  rcases le_total (x+y-upperContact q x) (lowerContact q y) with e|e
  · obtain ⟨F,f,t⟩ := h.lower_hit hy
    apply step f
    rw [inputTop,max_eq_left e]
    rcases le_total x (lowerContact q y) with r|r
    · rw [min_eq_left r]
      linarith only [t,f.1.lip_x hx.1 r (h.lower_unit hy).2 hy]
    rw [min_eq_right r]
    exact t.ge.trans (f.1.mono_x (h.lower_unit hy).1 r hx.2 hy)
  obtain ⟨F,f,t⟩ := h.upper_hit hx
  apply step f
  rw [inputTop,max_eq_right e]
  rcases le_total (upperContact q x) y with r|r
  · exact (min_le_left _ _).trans
      (t.ge.trans (f.1.mono_y hx (h.upper_unit hx).1 r hy.2))
  apply le_trans (min_le_right _ _)
  linarith only [t,f.1.lip_y hx hy.1 r (h.upper_unit hx).2]

theorem Tent.graph_step (h : Tent q) (d : Copula D) (he : 0 ≤ ε)
    (check : ∀ ⦃t⦄, UnitPt t → t ≤ D t (upperContact q t)+ε)
    (hx : UnitPt x) (hy : UnitPt y) : inputTop q x y ≤ D x y+ε := by
  have k := h.lower_unit hy
  have i : lowerContact q y ≤ D (lowerContact q y) y + ε := by
    rcases k.1.eq_or_lt with e|e
    · rw [← e,d.zeroLeft hy]; linarith
    have v := check k
    rwa [h.inverse_at hy e] at v
  unfold inputTop
  rcases le_total (x+y-upperContact q x) (lowerContact q y) with l|l
  · rw [max_eq_left l]
    rcases le_total x (lowerContact q y) with a|a
    · apply le_trans (min_le_left _ _)
      linarith only [i,d.lip_x hx.1 a k.2 hy]
    apply le_trans (min_le_right _ _)
    linarith only [i,d.mono_x k.1 a hx.2 hy]
  rw [max_eq_right l]
  rcases le_total (upperContact q x) y with a|a
  · apply le_trans (min_le_left _ _)
    linarith only [check hx,d.mono_y hx (h.upper_unit hx).1 a hy.2]
  apply le_trans (min_le_right _ _)
  linarith only [check hx,d.lip_y hx hy.1 a (h.upper_unit hx).2]

theorem Tent.graph_test (h : Tent q) (d : Copula D) (he : 0 ≤ ε) :
    Within (inputDiagonal q) D ε ↔ Tests D (upperContact q) 1 ε := by
  constructor
  · intro b t l r
    have i : UnitPt t := ⟨l,r⟩
    obtain ⟨F,f,g⟩ := h.upper_hit i
    exact ⟨g.ge.trans (b f i (h.upper_unit i)),g.ge.trans (b f.flip (h.upper_unit i) i)⟩
  intro b F f x y hx hy
  rcases le_total x y with e|e
  · exact (h.obstacle f hx hy e).trans (h.graph_step d he (fun _ i => (b i.1 i.2).1) hx hy)
  exact (h.obstacle f.flip hy hx e).trans
    (h.graph_step d.flip he (fun _ i => (b i.1 i.2).2) hy hx)

def rowSeed (q : ℝ → ℝ) := contactInterpolant (upperContact q) (lowerContact q)
def commonBound (q : ℝ → ℝ) := alternatingLimit (rowSeed q)

theorem Tent.seed_copula (h : Tent q) : Copula (rowSeed q) := h.arc.knots.copula

theorem Tent.seed_covers (h : Tent q) : Covers (BelowDiag (inputDiagonal q)) (rowSeed q) := by
  have g : Tests (rowSeed q) (upperContact q) 1 0 := by
    intro t l r
    have a : UnitPt t := ⟨l,r⟩
    change t ≤ rowSeed q t (upperContact q t) + 0 ∧ t ≤ rowSeed q (upperContact q t) t + 0
    rw [add_zero,add_zero]
    refine ⟨?_,(h.arc.hits a).2⟩
    rcases (h.upper_unit a).2.eq_or_lt with e|e
    · rw [e,h.seed_copula.oneRight a]
    exact (h.arc.knots.first (h.upper_unit a) (h.other_inverse a e).ge).ge
  have p := (h.graph_test h.seed_copula le_rfl).mpr g
  intro F f x y hx hy
  simpa only [add_zero] using p f hx hy

theorem Tent.seed_forced (h : Tent q) (f : Covers (BelowDiag (inputDiagonal q)) B)
    (b : ∀ ⦃y⦄, UnitPt y → Bends 0 1 (fun t => B t y)) : Under (rowSeed q) B := by
  obtain ⟨F,i,_⟩ := h.upper_hit zero_pt
  apply h.arc.knots.under b
  · intro y e
    obtain ⟨G,g,j⟩ := h.lower_hit e
    exact j.ge.trans (f g (h.lower_unit e) e)
  · intro y e
    obtain ⟨G,g,j⟩ := h.upper_hit e
    exact j.ge.trans (f g.flip (h.upper_unit e) e)
  · intro y e
    exact (i.1.zeroLeft e).ge.trans (f i zero_pt e)
  intro y e
  exact (i.1.oneLeft e).ge.trans (f i one_pt e)

theorem Tent.least_separate (h : Tent q) :
    LeastSeparate (BelowDiag (inputDiagonal q)) (commonBound q) := by
  have d := h.seed_copula
  exact ⟨d.hull_shaped.bend,fun _ f _ _ i j => (h.seed_covers f i j).trans (d.to_hull i j),
    fun _ b f => d.hull_under (h.seed_forced f (fun _ e => b.1 e.1 e.2)) b⟩

theorem convex_ceiling (h : Tent q) : LeastBound (BelowDiag (inputDiagonal q)) (commonBound q) :=
  ⟨h.seed_copula.hull_shaped,h.least_separate.2.1,fun _ s => h.least_separate.2.2 s.bend⟩

theorem convex_shortfall (h : Tent q) (d : Shaped D) (he : 0 ≤ ε) :
    Tests D (upperContact q) 1 ε ↔ ∀ ⦃x y⦄, UnitPt x → UnitPt y → commonBound q x y ≤ D x y+ε :=
  (h.graph_test d.toCopula he).symm.trans ((convex_ceiling h).tolerance (fun _ i => i.1) d he)

end CommonBounds
