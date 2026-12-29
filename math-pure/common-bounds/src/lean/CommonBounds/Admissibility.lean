module

public import CommonBounds.Uniform

/-! # Recovering the shape laws from an actual limit -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology

variable {x y z : ℝ} {F L : Sheet} {P : Sheet → Prop}

def GroundedTail (L : Sheet) : Prop :=
  ∀ ⦃x⦄, 0 ≤ x → L 0 x = 0 ∧ L x 0 = 0

theorem ray_closed (h : 0 ≤ x) : ∀ᶠ t in 𝓝[>] (0:ℝ), UnitPt (t*x) := by
  rcases h.eq_or_lt with i|i
  · exact Eventually.of_forall fun t => by rw [← i,mul_zero]; exact zero_pt
  exact ray_unit i

theorem HasTail.closed (l : HasTail F L) (a : Copula F) (b : GroundedTail L)
    (i : 0 ≤ x) (j : 0 ≤ y) :
    Tendsto (fun s : ℝ => F (s*x) (s*y)/s) (𝓝[>] 0) (𝓝 (L x y)) := by
  rcases i.eq_or_lt with e|e
  · rw [← e,(b j).1]
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [ray_closed j] with t u
    rw [mul_zero,a.zeroLeft u,zero_div]
  rcases j.eq_or_lt with t|t
  · rw [← t,(b i).2]
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [ray_closed i] with s u
    rw [mul_zero,a.zeroRight u,zero_div]
  exact l e t

theorem tail_chord {f g : ℝ → ℝ → ℝ}
    (b : ∀ ⦃u⦄, UnitPt u → Bends 0 1 (fun x => f x u))
    (v : ∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y →
      Tendsto (fun s : ℝ => f (s*x) (s*y)/s) (𝓝[>] 0) (𝓝 (g x y)))
    {u : ℝ} (j : 0 ≤ u) (i : 0 ≤ x) (e : x ≤ y) (w : y ≤ z) :
    Chord (fun t => g t u) x y z := by
  apply le_of_tendsto_of_tendsto
    (((v i j).const_mul (z-y)).add ((v ((i.trans e).trans w) j).const_mul (y-x)))
    ((v (i.trans e) j).const_mul (z-x))
  filter_upwards [ray_closed j,ray_closed ((i.trans e).trans w),self_mem_nhdsWithin] with s k a p
  have ps : 0 < s := p
  have d := b k (mul_nonneg ps.le i) (mul_le_mul_of_nonneg_left e ps.le)
    (mul_le_mul_of_nonneg_left w ps.le) a.2
  unfold Chord at d
  simp only [← mul_div_assoc,← add_div]
  apply (div_le_div_iff_of_pos_right ps).mpr
  apply le_of_mul_le_mul_left _ ps
  linarith only [d]

theorem HasTail.admissible (l : HasTail F L) (a : Shaped F) (b : GroundedTail L) :
    TailData L where
  surface := by
    have h ⦃x y : ℝ⦄ (i : 0 ≤ x) (j : 0 ≤ y) := l.closed a.toCopula b i j
    intro r _
    constructor
    · intro x y i _ j _
      apply ge_of_tendsto (h i j)
      filter_upwards [ray_closed i,ray_closed j,self_mem_nhdsWithin] with s u v p
      exact div_nonneg (a.nonneg u v) (show 0 < s from p).le
    · intro x y u i e _ j _
      apply le_of_tendsto_of_tendsto (h i j) (h (i.trans e) j)
      filter_upwards [ray_closed i,ray_closed (i.trans e),ray_closed j,self_mem_nhdsWithin]
        with s m n k p
      have t : 0 < s := p
      exact div_le_div_of_nonneg_right
        (a.mono_x m.1 (mul_le_mul_of_nonneg_left e t.le) n.2 k) t.le
    · intro x y u i e _ j _
      apply le_of_tendsto_of_tendsto (h j i) (h j (i.trans e))
      filter_upwards [ray_closed i,ray_closed (i.trans e),ray_closed j,self_mem_nhdsWithin]
        with s m n k p
      have t : 0 < s := p
      exact div_le_div_of_nonneg_right
        (a.mono_y k m.1 (mul_le_mul_of_nonneg_left e t.le) n.2) t.le
    · exact ⟨fun _ j _ _ _ _ i e w _ => tail_chord (f:=F) (g:=L)
                (fun _ u => a.bend.1 u.1 u.2) h j i e w,
        fun _ j _ _ _ _ i e w _ => tail_chord (f:=transposeSheet F) (g:=transposeSheet L)
          (fun _ u => a.bend.2 u.1 u.2) (fun _ _ c d => h d c) j i e w⟩
    intro x y u v i e _ j w _
    apply le_of_tendsto_of_tendsto ((h i (j.trans w)).add (h (i.trans e) j))
      ((h i j).add (h (i.trans e) (j.trans w)))
    filter_upwards [ray_closed (i.trans e),ray_closed (j.trans w),self_mem_nhdsWithin]
      with s k d p
    have t : 0 < s := p
    have q := a.rect (mul_nonneg t.le i) (mul_le_mul_of_nonneg_left e t.le) k.2
      (mul_nonneg t.le j) (mul_le_mul_of_nonneg_left w t.le) d.2
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right q t.le
  cap := by
    intro x y i j
    apply le_of_tendsto (l.closed a.toCopula b i j)
    filter_upwards [ray_closed i,ray_closed j,self_mem_nhdsWithin] with s u v p
    have ps : 0 < s := p
    exact le_min ((div_le_iff₀' ps).mpr (a.le_x u v)) ((div_le_iff₀' ps).mpr (a.le_y u v))
  scale := by
    intro s x y p i j
    have h ⦃x y : ℝ⦄ (i : 0 ≤ x) (j : 0 ≤ y) := l.closed a.toCopula b i j
    apply tendsto_nhds_unique (h (mul_nonneg p.le i) (mul_nonneg p.le j))
    apply Tendsto.congr' _ (((h i j).comp (down_ray p)).const_mul s)
    filter_upwards [self_mem_nhdsWithin] with t u
    have z : 0 < t := u
    simp only [Function.comp_apply,mul_assoc]
    field_simp

theorem tail_with_lower_bound (a : Family P) (l : TailData L) (v : RayBelow P L) :
    ∃ B, Shaped B ∧ Covers P B ∧ HasTail B L ∧ Under L B := by
  have w := rate_modulus a l v
  exact ⟨_,fill_shaped l w,fill_covers a w (rate_controls a l v),tail_fill l w,
    fun _ _ i j => base_le_fill l w i j⟩

end CommonBounds
