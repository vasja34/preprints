module

public import CommonBounds.Blind
public import CommonBounds.Block
public import CommonBounds.Stability

/-! # Recovering the diagonal constraint from the contact set -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

variable {q r : ℝ → ℝ} {a b x y z u v : ℝ} {C : Sheet}

theorem Tent.mirrored (h : Tent q) (i : UnitPt x) (j : UnitPt y) :
    commonBound (reflected q) x y = x+y-1+commonBound q (1-x) (1-y) := by
  have eq : reflectedCeiling (inputDiagonal q) = inputDiagonal (reflected q) := by
    funext t
    unfold reflectedCeiling inputDiagonal reflected
    ring
  have c := convex_ceiling h
  have d := convex_ceiling h.reverse
  have t := c.2.1.survival
  rw [eq] at t
  have s := d.2.1.survival
  rw [← eq,pad_invol] at s
  refine le_antisymm (d.2.2 c.1.survival t i j) ?_
  have k := c.2.2 d.1.survival s i.reflect j.reflect
  unfold survivalTransform at k
  rw [sub_sub_cancel,sub_sub_cancel] at k
  linarith only [k]

theorem single_cap (c : BelowDiag (inputDiagonal q) C) (i : UnitPt x) (j : UnitPt y)
    (k : UnitPt z) : C x y ≤ z-q z+max 0 (x-z)+max 0 (y-z) := by
  have t := c.2 k
  unfold inputDiagonal at t
  have f : C x z ≤ z-q z+max 0 (x-z) := by
    rcases le_total x z with l|l
    · linarith only [c.1.mono_x i.1 l k.2 k,t,le_max_left 0 (x-z)]
    · linarith only [c.1.lip_x k.1 l i.2 k,t,le_max_right 0 (x-z)]
  rcases le_total y z with l|l
  · linarith only [c.1.mono_y i j.1 l k.2,f,le_max_left 0 (y-z)]
  · linarith only [c.1.lip_y i k.1 l j.2,f,le_max_right 0 (y-z)]

theorem shifted_block_covers (k : UnitPt z) (l : 0 ≤ a) (g : a < b) (m : b ≤ 1)
    (u' : a ≤ z) (v' : z ≤ b) (w : b-a = q z) :
    Covers (BelowDiag (inputDiagonal q)) (blockCopula a b) := by
  intro F c u v i j
  by_cases p : a ≤ u ∧ u ≤ b ∧ a ≤ v ∧ v ≤ b
  · obtain ⟨s,t,n,e⟩ := p
    rw [block_in g s t n e]
    have f := single_cap c i j k
    have low : a ≤ a+(u-a)*(v-a)/(b-a) := le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have w₁ : max 0 (u-z) ≤ b-z := max_le (by linarith) (by linarith)
    have w₂ : max 0 (v-z) ≤ b-z := max_le (by linarith) (by linarith)
    rcases le_total u z with h|h
    · rw [max_eq_left (sub_nonpos.mpr h)] at f
      linarith only [low,f,w₂,w]
    rcases le_total v z with d|d
    · rw [max_eq_left (sub_nonpos.mpr d)] at f
      linarith only [low,f,w₁,w]
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr d)] at f
    apply le_trans (b:=u+v-b) (by linarith only [f,w,u'])
    rw [← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr g)]
    linarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr e)]
  rw [block_out l g m j p]
  exact le_min (c.1.le_x i j) (c.1.le_y i j)

theorem Tent.interval_loss (h : Tent q) (i : UnitPt x) (j : UnitPt y)
    (p : x ≤ z) (s : z ≤ y) (t : y-x < q z) :
    (q z-(y-x))^2 ≤ 4*q z*(x-commonBound q x y) := by
  have k : UnitPt z := ⟨i.1.trans p,s.trans j.2⟩
  let a := (x+y-q z)/2
  let b := (x+y+q z)/2
  have l : 0 ≤ a := by unfold a; linarith [h.cap k,i.1]
  have m : b ≤ 1 := by unfold b; linarith [h.edge k,j.2]
  have w : b-a = q z := by unfold a b; ring
  have ax : a ≤ x := by unfold a; linarith
  have yb : y ≤ b := by unfold b; linarith
  have g : a < b := by linarith
  have f := shifted_block_covers k l g m (ax.trans p) (s.trans yb) w
  have d := (convex_ceiling h).2.2 (block_shaped l g m) f i j
  rw [block_in g ax (by linarith) (by linarith) yb, w, ← sub_le_iff_le_add',
    le_div_iff₀ (by linarith : 0 < q z)] at d
  unfold a at d
  linarith only [d]

theorem Tent.contact_iff (h : Tent q) (i : UnitPt x) (j : UnitPt y) (l : x ≤ y) :
    commonBound q x y = x ↔ ∀ ⦃z⦄, x ≤ z → z ≤ y → q z ≤ y-x := by
  constructor
  · intro c z p s
    by_contra! t
    have e := h.interval_loss i j p s t
    rw [c,sub_self,mul_zero] at e
    exact (sq_pos_of_pos (sub_pos.mpr t)).not_ge e
  · exact fun c => h.saturated i j l (fun _ _ p s => c p s)

/-- Lengths of contact intervals enclosing z, including degenerate intervals. -/
def contactLengths (B : Sheet) (z : ℝ) : Set ℝ :=
  {d | ∃ x y, UnitPt x ∧ UnitPt y ∧ x ≤ z ∧ z ≤ y ∧ B x y = x ∧ d = y-x}

theorem Tent.end_contact (h : Tent q) (k : UnitPt z) :
    commonBound q (z-q z) z = z-q z ∨ commonBound q z (z+q z) = z := by
  have a : UnitPt (z-q z) := ⟨sub_nonneg.mpr (h.cap k),by linarith [h.pos k,k.2]⟩
  have b : UnitPt (z+q z) := ⟨add_nonneg k.1 (h.pos k),by linarith [h.edge k]⟩
  by_cases s : ∀ x, UnitPt x → x ≤ z → q x ≤ q z
  · left
    exact h.saturated a k (by linarith [h.pos k]) (fun x i _ e => by linarith [s x i e])
  push Not at s
  obtain ⟨x,i,t,p⟩ := s
  right
  refine h.saturated k b (by linarith [h.pos k]) ?_
  intro y j l _
  by_contra! u
  exact (h.between i j t l p (by linarith : q z < q y)).false

theorem Tent.shortest (h : Tent q) (k : UnitPt z) :
    IsLeast (contactLengths (commonBound q) z) (q z) := by
  constructor
  · rcases h.end_contact k with l|l
    · have i : UnitPt (z-q z) := ⟨sub_nonneg.mpr (h.cap k),by linarith [h.pos k,k.2]⟩
      exact ⟨_,_,i,k,by linarith [h.pos k],le_rfl,l,by ring⟩
    have j : UnitPt (z+q z) := ⟨add_nonneg k.1 (h.pos k),by linarith [h.edge k]⟩
    exact ⟨_,_,k,j,le_rfl,by linarith [h.pos k],l,by ring⟩
  · rintro _ ⟨x,y,i,j,p,s,d,rfl⟩
    exact (h.contact_iff i j (p.trans s)).mp d p s

theorem Tent.read_left (h : Tent q) (i : UnitPt x) (k : UnitPt z) (p : x ≤ z)
    (j : UnitPt u) (s : z ≤ q u) :
    commonBound q x z = x ↔ x ≤ inputDiagonal q z := by
  rw [h.contact_iff i k p]
  unfold inputDiagonal
  constructor
  · intro d
    linarith [d p le_rfl]
  intro d t l r
  by_contra! bad
  exact (h.between (show UnitPt t from ⟨i.1.trans l,r.trans k.2⟩) j r
    (s.trans (h.cap j)) (show q z < q t by linarith)
    (show q z < q u by linarith [h.cap ⟨i.1.trans l,r.trans k.2⟩])).false

theorem ceiling_order (h : Tent q) (f : Tent r) :
    (∀ ⦃x y⦄, UnitPt x → UnitPt y → commonBound q x y ≤ commonBound r x y) ↔
    ∀ ⦃z⦄, UnitPt z → inputDiagonal q z ≤ inputDiagonal r z := by
  constructor
  · intro s z k
    obtain ⟨x,y,i,j,p,l,d,e⟩ := (h.shortest k).1
    have g := le_antisymm ((convex_ceiling f).1.le_x i j) (d.ge.trans (s i j))
    have t := (f.shortest k).2 (show q z ∈ contactLengths _ z from ⟨_,_,i,j,p,l,g,e⟩)
    unfold inputDiagonal
    linarith
  · intro s x y i j
    exact (convex_ceiling h).2.2 (convex_ceiling f).1
      (fun _ c => (convex_ceiling f).2.1 ⟨c.1,fun _ k => (c.2 k).trans (s k)⟩) i j

end CommonBounds
