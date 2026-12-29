module

public import CommonBounds.Distant

/-! # A scaled comparison on a smaller square -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology Set

def shrinkLaw (k : ℝ) (F : Sheet) (x y : ℝ) :=
  if x ≤ k ∧ y ≤ k then k * F (x/k) (y/k) else min x y

variable {q r : ℝ → ℝ} {k x y : ℝ} {C : Sheet}

theorem unit_div (kp : 0 < k) (i : 0 ≤ x) (u : x ≤ k) : UnitPt (x/k) :=
  ⟨div_nonneg i kp.le,(div_le_one kp).mpr u⟩

theorem Shaped.shrink_rows (c : Shaped C) (kp : 0 < k) (i : UnitPt x) :
    Bends 0 1 (shrinkLaw k C x) := by
  rcases le_or_gt x k with e|e
  · have xu := unit_div kp i.1 e
    apply Bends.capped (r:=k) (M:=x)
    · intro a b d a0 ab bd dk
      have ak := ab.trans (bd.trans dk)
      have m := c.bend.2 xu.1 xu.2 (div_nonneg a0 kp.le)
        (div_le_div_of_nonneg_right ab kp.le) (div_le_div_of_nonneg_right bd kp.le)
        ((div_le_one kp).mpr dk)
      rw [Chord,shrinkLaw,shrinkLaw,shrinkLaw,ite_eq_left (And.intro e ak),
        ite_eq_left (And.intro e dk),ite_eq_left (And.intro e (bd.trans dk))]
      unfold Chord at m
      rw [← sub_div,← sub_div,← sub_div] at m
      have p := mul_le_mul_of_nonneg_left m (sq_nonneg k)
      field_simp at p
      linarith only [mul_le_mul_of_nonneg_left p kp.le]
    · rw [shrinkLaw,ite_eq_left (And.intro e le_rfl),div_self kp.ne',c.oneRight xu,
        mul_div_cancel₀ _ kp.ne']
    · intro t t0 _
      rw [shrinkLaw]
      split
      · rename_i u
        exact (mul_le_mul_of_nonneg_left (c.le_x xu (unit_div kp t0 u.2)) kp.le).trans_eq
          (mul_div_cancel₀ _ kp.ne')
      exact min_le_left _ _
    · intro t w
      rw [shrinkLaw,ite_eq_right (fun j => w.not_ge j.2),min_eq_left (e.trans w.le)]
  intro a b d _ ab bd _
  have u : Chord (fun _ => x) a b d := by unfold Chord; linarith
  have v : Chord (fun z => z) a b d := by unfold Chord; linarith
  simpa only [shrinkLaw,e.not_ge,false_and,↓reduceIte,Chord] using u.infimum v ab bd

theorem Shaped.shrink (c : Shaped C) (kp : 0 < k) :
    Separate 0 1 (shrinkLaw k C) := by
  refine ⟨?_,fun _ l u => c.shrink_rows kp ⟨l,u⟩⟩
  intro y a b
  have j (x : ℝ) : shrinkLaw k C x y = shrinkLaw k (transposeSheet C) y x := by
    unfold shrinkLaw transposeSheet
    rw [min_comm x y]
    split <;> split <;> first | rfl | tauto
  rw [show (fun x => shrinkLaw k C x y) = shrinkLaw k (transposeSheet C) y from funext j]
  exact c.flip.shrink_rows kp ⟨a,b⟩

theorem Tent.shrink_input (g : Tent q) (kp : 0 < k)
    (s : ∀ ⦃t⦄, UnitPt t → k*q t ≤ r (k*t))
    (c : BelowDiag (inputDiagonal r) C) (i : UnitPt x) (j : UnitPt y)
    (xy : x ≤ y) (yk : y ≤ k) :
    C x y ≤ k * commonBound q (x/k) (y/k) := by
  have u := unit_div kp i.1 (xy.trans yk)
  have v := unit_div kp j.1 yk
  obtain ⟨F,f,m⟩ := g.exact_top u v (div_le_div_of_nonneg_right xy kp.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left ((convex_ceiling g).2.1 f u v) kp.le)
  rw [m,← div_le_iff₀' kp]
  apply (g.interval_top u v (div_le_div_of_nonneg_right xy kp.le)).mpr
  refine ⟨div_le_div_of_nonneg_right (c.1.le_x i j) kp.le,?_⟩
  intro t l e
  have a := (div_le_iff₀' kp).mp l
  have b := (le_div_iff₀' kp).mp e
  have z := diagonal_step c i j a b
  have w := s (show UnitPt t from ⟨u.1.trans l,e.trans v.2⟩)
  rw [div_le_iff₀' kp,mul_sub,mul_div_cancel₀ _ kp.ne']
  linarith

theorem shrink_comparison (g : Tent q) (p : Tent r) (kp : 0 < k)
    (s : ∀ ⦃t⦄, UnitPt t → k*q t ≤ r (k*t)) :
    Under (commonBound r) (shrinkLaw k (commonBound q)) := by
  apply p.least_separate.2.2 ((convex_ceiling g).1.shrink kp)
  intro C c x y i j
  unfold shrinkLaw
  split
  · rename_i h
    rcases le_total x y with xy|xy
    · exact g.shrink_input kp s c i j xy h.2
    rw [g.symmetry (unit_div kp i.1 h.1) (unit_div kp j.1 h.2)]
    exact g.shrink_input kp s c.flip j i xy h.1
  exact le_min (c.1.le_x i j) (c.1.le_y i j)

theorem Tent.scaled_gap (g : Tent q) (kp : 0 < k) (ku : k ≤ 1) (i : UnitPt x) :
    k*q x ≤ q (k*x) := by
  have u := mul_le_of_le_one_left i.1 ku
  have z := g.bend le_rfl (mul_nonneg kp.le i.1) u i.2
  unfold Chord at z
  rcases i.1.eq_or_lt with a|a
  · rw [← a,mul_zero,show q 0 = 0 from le_antisymm (g.cap zero_pt) (g.pos zero_pt),mul_zero]
  apply le_of_mul_le_mul_left _ a
  linarith only [z,mul_nonneg (sub_nonneg.mpr u) (g.pos zero_pt)]

theorem trim_comparison (g : Tent q) {a : ℝ} (s : Slope q a)
    (kp : 0 < k) (ku : k ≤ 1) {h : ℝ} (hp : 0 < h) :
    Under (commonBound (trimGap q (k*h))) (shrinkLaw k (commonBound (trimGap q h))) := by
  apply shrink_comparison (s.trim hp).tent (s.trim (mul_pos kp hp)).tent kp
  intro t i
  exact le_min ((mul_le_mul_of_nonneg_left (min_le_left (q t) h) kp.le).trans
    (g.scaled_gap kp ku i)) (mul_le_mul_of_nonneg_left (min_le_right _ _) kp.le)

variable {a t L h : ℝ}

theorem Slope.normal_bound (s : Slope q a) (l : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L))
    (i : 0 < t) (u : t ≤ 1) : normalRatio q a t ≤ L := by
  apply ge_of_tendsto l
  filter_upwards [Ioc_mem_nhdsGT i] with x j
  exact s.normal_order j.1 j.2 u

theorem normal_shrink (e : Under (commonBound r) (shrinkLaw k (commonBound q)))
    (kp : 0 < k) (ku : k ≤ 1) (i : 0 < t) (u : t ≤ 1) (a : ℝ) :
    k^(criticalExponent a-1) * normalRatio r a (k*t) ≤ normalRatio q a t := by
  have j := mul_le_of_le_one_right kp.le u
  have w : UnitPt (k*t) := ⟨(mul_pos kp i).le,j.trans ku⟩
  have p := e w w
  rw [shrinkLaw,ite_eq_left (And.intro j j),mul_div_cancel_left₀ _ kp.ne'] at p
  rw [normalRatio,normalRatio,Real.mul_rpow kp.le i.le,Real.rpow_sub_one kp.ne']
  have f : diagonalExcess r a (k*t) ≤ k*diagonalExcess q a t := by unfold diagonalExcess; linarith only [p]
  have z := Real.rpow_pos_of_pos kp (criticalExponent a)
  have y := Real.rpow_pos_of_pos i (criticalExponent a)
  field_simp
  exact f

theorem trimmed_limit (s : Slope q a) (l : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L))
    (p : 0 < h) (u : h ≤ 1) :
    ∃ m : ℝ, 0 < m ∧ Tendsto (normalRatio (trimGap q h) a) (𝓝[>] 0) (𝓝 m) := by
  have g : ∀ ⦃t⦄, UnitPt t → h*q t ≤ trimGap q h (h*t) := by
    intro t i
    exact le_min (s.tent.scaled_gap p u i)
      (mul_le_of_le_one_right p.le ((s.tent.cap i).trans i.2))
  have b := s.trim p
  have e := shrink_comparison s.tent b.tent p g
  have lp := lt_of_lt_of_le (show 0 < 1-2*gammaSlope a by linarith [s.base.2])
    ((s.scaled zero_lt_one le_rfl).trans (s.normal_bound l zero_lt_one le_rfl))
  have hp := Real.rpow_pos_of_pos p (criticalExponent a-1)
  apply Exists.imp (fun _ y => ⟨y.1,y.2.1⟩) (b.limit_of_bound ?_)
  refine ⟨L/h^(criticalExponent a-1),h,div_pos lp hp,p,u,?_⟩
  intro t t0 j
  have i := div_pos t0 p
  have v := (div_le_one p).mpr j
  have w := (normal_shrink e p u i v a).trans (s.normal_bound l i v)
  rw [mul_div_cancel₀ _ p.ne'] at w
  exact (div_le_iff₀ (Real.rpow_pos_of_pos t0 (criticalExponent a))).mp
    ((le_div_iff₀' hp).mpr w)

theorem slope_order (s : Slope q a) (j : Slope r a) {M : ℝ}
    (l : Tendsto (normalRatio q a) (𝓝[>] 0) (𝓝 L))
    (m : Tendsto (normalRatio r a) (𝓝[>] 0) (𝓝 M))
    (d : ∀ ⦃t⦄, UnitPt t → inputDiagonal q t ≤ inputDiagonal r t) : L ≤ M := by
  have w := ceiling_stability s.tent j.tent (le_refl (0:ℝ)) (fun _ u => by
    rw [add_zero];exact d u)
  apply le_of_tendsto l
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t i
  apply le_trans _ (j.normal_bound m i.1 i.2)
  have e : UnitPt t := ⟨i.1.le,i.2⟩
  have u := w e e
  rw [addOffset,add_zero] at u
  exact div_le_div_of_nonneg_right (sub_le_sub u le_rfl) (Real.rpow_nonneg i.1.le _)

theorem trim_order (s : Slope q a) {M : ℝ}
    (p : 0 < k) (u : k ≤ h)
    (l : Tendsto (normalRatio (trimGap q h) a) (𝓝[>] 0) (𝓝 L))
    (m : Tendsto (normalRatio (trimGap q k) a) (𝓝[>] 0) (𝓝 M)) :
    L ≤ M ∧ k^(criticalExponent a-1)*M ≤ h^(criticalExponent a-1)*L := by
  have hp := p.trans_le u
  have o := s.trim hp
  refine ⟨slope_order o (s.trim p) l m (fun _ _ => sub_le_sub_left (min_le_min le_rfl u) _),?_⟩
  have i := div_pos p hp
  have j := (div_le_one hp).mpr u
  have e := trim_comparison s.tent s i j hp
  rw [div_mul_cancel₀ _ hp.ne'] at e
  have z : (k/h)^(criticalExponent a-1)*M ≤ L := by
    have c := (m.comp (zoom i)).const_mul ((k/h)^(criticalExponent a-1))
    apply le_of_tendsto c
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t v
    simp only [Function.comp_apply,mul_comm t (k/h)]
    exact (normal_shrink e i j v.1 v.2 a).trans (o.normal_bound l v.1 v.2)
  rwa [Real.div_rpow p.le hp.le,div_mul_eq_mul_div,
    div_le_iff₀' (Real.rpow_pos_of_pos hp _)] at z

end CommonBounds
