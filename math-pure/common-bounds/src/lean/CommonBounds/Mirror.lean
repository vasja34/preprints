module

public import CommonBounds.Ceiling
public import CommonBounds.Powers

/-! # A comparison running from a larger square towards the origin -/

@[expose] public section
noncomputable section
namespace CommonBounds

def mirror (r : ℝ) (d : ℝ → ℝ) (x : ℝ) := 2*x-r + d (r-x)
def opposite (r : ℝ) (k : ℝ → ℝ) (x : ℝ) := 1-k (r-x)
def backwardSheet (d k : ℝ → ℝ) (x y : ℝ) :=
  if x ≤ y then d y - (y-x)*k y else d x - (x-y)*k x

variable {r x y z t : ℝ} {d k p q : ℝ → ℝ} {B : Sheet}

theorem mirror_cont (r : ℝ) (h : Continuous d) : Continuous (mirror r d) :=
  ((continuous_id'.const_mul 2).sub continuous_const).add
    (h.comp (continuous_const.sub continuous_id'))

theorem mirror_deriv (r : ℝ) (h : HasDerivAt d (2*k (r-x)) (r-x)) :
    HasDerivAt (mirror r d) (2*opposite r k x) x := by
  have j := hasDerivAt_id' x
  convert ((j.const_mul 2).sub_const r).add (h.comp x (j.const_sub r)) using 1
  · rfl
  simp only [opposite]
  ring

theorem Shaped.rising (h : Shaped B) : Rising B :=
  ⟨h.bend,fun _ _ _ a b c d => h.mono_x a b c d,fun _ _ _ a b c d => h.mono_y d a b c⟩

theorem backward (h : Shaped B) (x0 : 0 ≤ x) (xr : x ≤ r) (r1 : r ≤ 1)
    (dcont : Continuous d) (endpt : d r ≤ B r r)
    (check : ∀ ⦃t⦄, x < t → t < r → ∃ v, 0 ≤ v ∧ v < t ∧ v ≤ B t v ∧ v ≤ B v t ∧
      HasDerivAt d (2*k t) t ∧ d t - (t-v)*k t ≤ v) :
    d x ≤ B x x := by
  have j : mirror 1 d (1-r) ≤ survivalTransform B (1-r) (1-r) := by
    unfold mirror survivalTransform
    rw [sub_sub_cancel]
    linarith
  have a := h.survival.rising
  suffices g : mirror 1 d (1-x) ≤ survivalTransform B (1-x) (1-x) by
    unfold mirror survivalTransform at g
    rw [sub_sub_cancel] at g
    linarith
  apply a.compare (k := opposite 1 k) (sub_nonneg.mpr r1) (sub_le_sub_left xr _)
    (sub_le_self _ x0) (mirror_cont _ dcont) j
  intro t l i
  obtain ⟨v,p,m,f,g,dd,w⟩ := check (show x < 1-t by linarith) (by linarith)
  refine ⟨1-v,by linarith,by linarith,?_,?_,mirror_deriv _ dd,?_⟩
  · unfold survivalTransform; rw [sub_sub_cancel]; linarith
  · unfold survivalTransform; rw [sub_sub_cancel]; linarith
  unfold mirror opposite
  linarith only [w]

theorem back_order (e : x ≤ y) : backwardSheet d k x y = d y - (y-x)*k y := ite_eq_left e

theorem back_sym (d k : ℝ → ℝ) (x y : ℝ) : backwardSheet d k x y = backwardSheet d k y x := by
  rcases lt_trichotomy x y with h|h|h
  · rw [back_order h.le]
    exact (ite_eq_right h.not_ge).symm
  · rw [h]
  rw [back_order h.le]
  exact ite_eq_right h.not_ge

theorem back_mirror (r : ℝ) (d k : ℝ → ℝ) (x y : ℝ) :
    backwardSheet d k x y = x+y-r + affineSheet (mirror r d) (opposite r k) (r-x) (r-y) := by
  rcases le_total x y with l|l
  · rw [back_order l,fan_sym,fan_order (sub_le_sub_left l r)]
    unfold mirror opposite
    rw [sub_sub_cancel]
    ring
  rw [back_sym,back_order l,fan_order (sub_le_sub_left l r)]
  unfold mirror opposite
  rw [sub_sub_cancel]
  ring

structure ReverseProfile (r : ℝ) (d k p : ℝ → ℝ) : Prop where
  endD : d r = r
  endK : k r ≤ 1
  level : Smooth r d (fun t => 2*k t)
  slope : Smooth r k p
  nonneg : ∀ ⦃x⦄, 0 < x → x < r → 0 ≤ p x
  inc : ∀ ⦃x y⦄, 0 < x → x ≤ y → y < r → p x ≤ p y

theorem ReverseProfile.reverse (h : ReverseProfile r d k p) :
    Profile r (mirror r d) (opposite r k) (fun x => p (r-x)) where
  zero := by simp [mirror,h.endD]
  start := by simpa [opposite] using h.endK
  level := by
    refine ⟨mirror_cont _ h.level.1,?_⟩
    intro x l i
    exact mirror_deriv _ (h.level.2 (sub_pos.mpr i) (sub_lt_self _ l))
  slope := by
    refine ⟨continuous_const.sub (h.slope.1.comp (continuous_const.sub continuous_id')),?_⟩
    intro x l i
    have e := h.slope.2 (sub_pos.mpr i) (sub_lt_self _ l)
    convert (e.comp x ((hasDerivAt_id' x).const_sub r)).const_sub 1 using 1
    · rfl
    ring
  nonneg := fun _ l i => h.nonneg (sub_pos.mpr i) (sub_lt_self _ l)
  dec := by
    intro u v l i j
    exact h.inc (sub_pos.mpr j) (sub_le_sub_left i _) (sub_lt_self _ l)

theorem ReverseProfile.bends (h : ReverseProfile r d k p) : Separate 0 r (backwardSheet d k) := by
  have aux : ∀ ⦃v⦄, 0 ≤ v → v ≤ r → Bends 0 r (fun x => backwardSheet d k x v) := by
    intro v l i x y z x0 xy yz zr
    have a := h.reverse.surface.bend.1 (sub_nonneg.mpr i) (sub_le_self r l)
      (sub_nonneg.mpr zr) (sub_le_sub_left yz _) (sub_le_sub_left xy _) (sub_le_self r x0)
    unfold Chord at *
    simp only [back_mirror r d k]
    linarith only [a]
  refine ⟨aux,?_⟩
  intro v l i
  rw [show backwardSheet d k v = (fun t => backwardSheet d k t v) from funext (back_sym d k v)]
  exact aux l i

def outerCap (r : ℝ) (F : Sheet) : Sheet :=
  fun x y => if x ≤ r ∧ y ≤ r then clipMargins F x y else min x y

theorem Bends.capped {f : ℝ → ℝ} {M : ℝ} (h : Bends 0 r f)
    (top : f r = M) (cap : ∀ ⦃x⦄, 0 ≤ x → x ≤ 1 → f x ≤ M)
    (flat : ∀ ⦃x⦄, r < x → f x = M) : Bends 0 1 f := by
  intro s t u s0 st tu u1
  rcases le_or_gt u r with i|i
  · exact h s0 st tu i
  unfold Chord
  rw [flat i]
  have l := cap s0 ((st.trans tu).trans u1)
  rcases le_or_gt t r with j|j
  · have m := h s0 st j le_rfl
    unfold Chord at m
    rw [top] at m
    have g : f s ≤ f t := by
      rcases (st.trans j).eq_or_lt with e|e
      · rw [show s = t by linarith]
      apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
      linarith only [m,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr st)]
    linarith only [m,mul_le_mul_of_nonneg_left g (sub_nonneg.mpr i.le)]
  rw [flat j]
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr tu)]

theorem ReverseProfile.finish (h : ReverseProfile r d k p) :
    Separate 0 1 (outerCap r (backwardSheet d k)) := by
  have sym (s t : ℝ) : outerCap r (backwardSheet d k) s t = outerCap r (backwardSheet d k) t s := by
    unfold outerCap clipMargins
    rw [min_comm s t,back_sym d k s t]
    split <;> split <;> first | rfl | tauto
  have aux : ∀ ⦃u⦄, 0 ≤ u → u ≤ 1 → Bends 0 1 (outerCap r (backwardSheet d k) u) := by
    intro u u0 _
    rcases le_or_gt u r with i|i
    · apply Bends.capped (r := r) (M := u)
      · apply (h.bends.clip.2 u0 i).transfer le_rfl le_rfl
        intro t _ e
        exact ite_eq_left ⟨i,e⟩
      · rw [outerCap,ite_eq_left (And.intro i le_rfl),clipMargins,min_eq_left i,
          back_order i,h.endD]
        exact min_eq_left (by
          linarith only [mul_le_mul_of_nonneg_left h.endK (sub_nonneg.mpr i)])
      · intro t _ _
        unfold outerCap clipMargins
        split
        · exact (min_le_left _ _).trans (min_le_left _ _)
        exact min_le_left _ _
      · intro t e
        rw [outerCap,ite_eq_right (fun k => e.not_ge k.2),min_eq_left (i.trans e.le)]
    intro a b c _ ab bc _
    have h₁ : Chord (fun _ => u) a b c := by unfold Chord; linarith
    have h₂ : Chord (fun t => t) a b c := by unfold Chord; linarith
    simpa only [outerCap,i.not_ge,false_and,↓reduceIte,Chord] using h₁.infimum h₂ ab bc
  refine ⟨?_,aux⟩
  intro u i j
  rw [show (fun t => outerCap r (backwardSheet d k) t u) = outerCap r (backwardSheet d k) u from
    funext (fun t => sym t u)]
  exact aux i j

theorem reverse_covers (s : ∀ ⦃t⦄, 0 ≤ t → t ≤ r →
    0 ≤ k t ∧ k t ≤ 1 ∧ q t ≤ d t - (t-q t)*k t) :
    Covers (BelowDiag q) (outerCap r (backwardSheet d k)) := by
  have aux : ∀ ⦃F⦄, BelowDiag q F → ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ y → y ≤ r →
      F x y ≤ d y - (y-x)*k y := by
    intro F f a b ha hb ab br
    obtain ⟨l,i,e⟩ := s hb.1 br
    have u := f.1.le_x ha hb
    have v := (f.1.mono_x ha.1 ab hb.2 hb).trans (f.2 hb)
    linarith only [e,u,v,mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr i),
      mul_nonneg (sub_nonneg.mpr u) l]
  intro F f x y hx hy
  have cap := le_min (f.1.le_x hx hy) (f.1.le_y hx hy)
  unfold outerCap
  split
  · rename_i i
    apply le_min cap
    rcases le_total x y with e|e
    · rw [back_order e]
      exact aux f hx hy e i.2
    rw [back_sym,back_order e]
    exact aux f.flip hy hx e i.1
  exact cap

theorem reverse_upper (c : Tent q) (h : ReverseProfile r d k p)
    (test : ∀ ⦃t⦄, 0 ≤ t → t ≤ r →
      0 ≤ k t ∧ k t ≤ 1 ∧ inputDiagonal q t ≤ d t - (t-inputDiagonal q t)*k t)
    (hx : UnitPt x) (xr : x ≤ r) :
    commonBound q x x ≤ d x := by
  have a := c.least_separate.2.2 h.finish (reverse_covers test) hx hx
  rw [outerCap,ite_eq_left (And.intro xr xr),clipMargins,back_order (le_refl x),
    sub_self,zero_mul,sub_zero] at a
  exact a.trans (min_le_right _ _)

end CommonBounds
