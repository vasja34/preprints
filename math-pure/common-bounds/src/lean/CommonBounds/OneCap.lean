module

public import CommonBounds.Witness
public import CommonBounds.Glue

/-! # The largest law with an upper bound at one diagonal cut

This is the classical one-point copula bound. The last operation takes
the minimum of two copulas only under a disjointness condition.
-/
@[expose] public section
noncomputable section
namespace CommonBounds.Price

variable {a d x y u v c : ℝ} {B F G : Sheet}

def excess (a x : ℝ) : ℝ := max 0 (x-a)
def cap (a d : ℝ) : Sheet :=
  fun x y => min (min x y) (d+excess a x+excess a y)

theorem excess_up (a : ℝ) (h : x ≤ y) : excess a x ≤ excess a y :=
  max_le_max le_rfl (sub_le_sub_right h _)

theorem excess_step (a : ℝ) (h : x ≤ y) : excess a y ≤ excess a x+(y-x) := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) (sub_nonneg.mpr h)
  unfold excess
  linarith only [le_max_right (0:ℝ) (x-a)]

theorem cap_rect (a d : ℝ) : Rect 0 1 (cap a d) := by
  intro i j s t _ ij _ _ st _
  unfold Mass cap
  let f (z w : ℝ) := d+excess a z+excess a w
  have i₁ := min_le_left (min i t) (f i t)
  have j₁ := min_le_left (min j s) (f j s)
  have i₂ := min_le_right (min i t) (f i t)
  have j₂ := min_le_right (min j s) (f j s)
  change min (min i t) (f i t) + min (min j s) (f j s) ≤
    min (min i s) (f i s) + min (min j t) (f j t)
  rcases min_choice (min i s) (f i s) with h|h <;>
    rcases min_choice (min j t) (f j t) with k|k <;> rw [h,k]
  · exact (add_le_add i₁ j₁).trans (min_mass ij st)
  · rcases le_total i s with g|g
    · rw [min_eq_left g]
      exact add_le_add (i₁.trans (min_le_left _ _)) (j₂.trans (add_le_add le_rfl (excess_up a st)))
    rw [min_eq_right g,add_comm _ (f j t)]
    exact add_le_add (i₂.trans (add_le_add (add_le_add le_rfl (excess_up a ij)) le_rfl))
      (j₁.trans (min_le_right _ _))
  · rcases le_total j t with g|g
    · rw [min_eq_left g]
      have p := i₁.trans (min_le_left _ _)
      have r : f j s ≤ f i s+(j-i) := by unfold f; linarith only [excess_step a ij]
      linarith only [p,j₂,r]
    rw [min_eq_right g]
    have p := j₁.trans (min_le_right _ _)
    have r : f i t ≤ f i s+(t-s) := by unfold f; linarith only [excess_step a st]
    linarith only [p,i₂,r]
  · apply (add_le_add i₂ j₂).trans
    unfold f
    exact le_of_eq (by ring)

theorem cap_low (h : x ≤ d) : cap a d x y = min x y := by
  apply min_eq_left
  exact (min_le_left x y).trans (h.trans (le_add_of_nonneg_right (le_max_left _ _) |>.trans
    (le_add_of_nonneg_right (le_max_left _ _))))

theorem cap_high (h : 2*a-d ≤ x) : cap a d x y = min x y := by
  apply min_eq_left
  apply (min_le_right x y).trans
  unfold excess
  linarith only [h,le_max_right (0:ℝ) (x-a),le_max_right (0:ℝ) (y-a)]

theorem cap_sym (a d x y : ℝ) : cap a d y x = cap a d x y := by
  unfold cap
  rw [min_comm y x,add_right_comm d]

theorem cap_law (l : 0 ≤ d) (h : 2*a-d ≤ 1) : Copula (cap a d) where
  zeroLeft := fun _ z => (cap_low l).trans (min_eq_left z.1)
  zeroRight := fun _ z => (cap_sym _ _ _ _).trans ((cap_low l).trans (min_eq_left z.1))
  oneLeft := fun _ z => (cap_high h).trans (min_eq_right z.2)
  oneRight := fun _ z => (cap_sym _ _ _ _).trans ((cap_high h).trans (min_eq_right z.2))
  rect := cap_rect _ _

theorem cap_at (h : d ≤ a) : cap a d a a = d := by
  simp [cap,excess,min_eq_right h]

theorem cap_above (b : Copula B) (k : UnitPt a) (p : B a a ≤ d)
    (i : UnitPt x) (j : UnitPt y) : B x y ≤ cap a d x y := by
  refine le_min (le_min (b.le_x i j) (b.le_y i j)) ?_
  have q : B x a ≤ d + excess a x := by
    rcases le_total x a with g|g
    · exact (b.mono_x i.1 g k.2 k).trans (p.trans (le_add_of_nonneg_right (le_max_left _ _)))
    unfold excess
    linarith only [p,b.lip_x k.1 g i.2 k,le_max_right (0:ℝ) (x-a)]
  rcases le_total y a with g|g
  · exact (b.mono_y i j.1 g k.2).trans (q.trans (le_add_of_nonneg_right (le_max_left _ _)))
  unfold excess at q ⊢
  linarith only [q,b.lip_y i k.1 g j.2,le_max_right (0:ℝ) (y-a)]

/-- On opposite sides of the cut the two formulas equal the largest copula.
The rectangle test then splits in the first coordinate only. -/
theorem cut_min (f : Copula F) (g : Copula G) (z : UnitPt c)
    (l : ∀ ⦃x y⦄, UnitPt x → UnitPt y → c ≤ x → F x y = min x y)
    (r : ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ c → G x y = min x y) :
    Copula (fun x y => min (F x y) (G x y)) := by
  have L : ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ c → min (F x y) (G x y) = F x y := by
    intro i j a b e
    rw [r a b e,min_eq_left (le_min (f.le_x a b) (f.le_y a b))]
  have R : ∀ ⦃x y⦄, UnitPt x → UnitPt y → c ≤ x → min (F x y) (G x y) = G x y := by
    intro i j a b e
    rw [l a b e,min_eq_right (le_min (g.le_x a b) (g.le_y a b))]
  refine ⟨fun _ h => by simp only [f.zeroLeft h,g.zeroLeft h,min_self],
    fun _ h => by simp only [f.zeroRight h,g.zeroRight h,min_self],
    fun _ h => by simp only [f.oneLeft h,g.oneLeft h,min_self],
    fun _ h => by simp only [f.oneRight h,g.oneRight h,min_self],?_⟩
  intro i j s t i₀ ij j₁ s₀ st t₁
  have a : UnitPt i := ⟨i₀,ij.trans j₁⟩
  have b : UnitPt j := ⟨i₀.trans ij,j₁⟩
  have d : UnitPt s := ⟨s₀,st.trans t₁⟩
  have e : UnitPt t := ⟨s₀.trans st,t₁⟩
  rcases le_total j c with u|u
  · simp only [Mass]
    rw [L a e (ij.trans u),L b d u,L a d (ij.trans u),L b e u]
    exact f.rect i₀ ij j₁ s₀ st t₁
  rcases le_total c i with v|v
  · simp only [Mass]
    rw [R a e v,R b d u,R a d v,R b e u]
    exact g.rect i₀ ij j₁ s₀ st t₁
  apply Mass.cut_x (z := c)
  · simp only [Mass]
    rw [L a e v,L z d le_rfl,L a d v,L z e le_rfl]
    exact f.rect i₀ v z.2 s₀ st t₁
  simp only [Mass]
  rw [R z e le_rfl,R b d u,R z d le_rfl,R b e u]
  exact g.rect z.1 u j₁ s₀ st t₁

end CommonBounds.Price
