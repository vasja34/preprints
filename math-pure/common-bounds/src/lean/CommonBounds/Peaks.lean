module

public import CommonBounds.Blind

/-! # Moving a peak into a gap of a fixed design -/

@[expose] public section
noncomputable section
namespace CommonBounds
variable {p t x y ε : ℝ} {m : ℕ}

def peakGap (p t : ℝ) := min (min t (1-t))
  (min (7/15-7/8*(p-t)) (7/15-7/8*(t-p)))

theorem peak_side (v : p ≤ 8/15) (j : 0 ≤ t) (l : t ≤ p) :
    7/8*t ≤ peakGap p t := by unfold peakGap; simp only [le_min_iff]; constructor <;> constructor <;> linarith

theorem peak_back (u : 7/15 ≤ p) (j : t ≤ 1) (l : p ≤ t) :
    7/8*(1-t) ≤ peakGap p t := by
  unfold peakGap
  simp only [le_min_iff]
  constructor <;> constructor <;> linarith

theorem peak_tent (u : 7/15 ≤ p) (v : p ≤ 8/15) : Tent (peakGap p) where
  bend := by
    intro x y z _ l r _
    have a : Chord (fun t => t) x y z := by unfold Chord; linarith
    have b : Chord (fun t => 1-t) x y z := by unfold Chord; linarith
    have c : Chord (fun t => 7/15-7/8*(p-t)) x y z := by unfold Chord; linarith
    have d : Chord (fun t => 7/15-7/8*(t-p)) x y z := by unfold Chord; linarith
    exact (a.infimum b l r).infimum (c.infimum d l r) l r
  pos := by
    intro t i
    rcases le_total t p with l|l
    · linarith [peak_side v i.1 l,i.1]
    · linarith [peak_back u i.2 l,i.2]
  cap := fun _ _ => (min_le_left _ _).trans (min_le_left _ _)
  edge := fun _ _ => (min_le_left _ _).trans (min_le_right _ _)

theorem peak_left (i : UnitPt x) (j : UnitPt y) (u : t ≤ x) (v : t ≤ y/8) :
    t ≤ testPlane (16/137) x y := by
  unfold testPlane
  linarith [mul_nonneg i.1 j.1,j.1]

theorem peak_upper (u : 7/15 ≤ p) (v : p ≤ 8/15) (i : UnitPt x) (j : UnitPt y) :
    commonBound (peakGap p) x y ≤ testPlane (16/137) x y := by
  refine plane_upper (peak_tent u v) ?_ i j
  intro C f a b g h ab
  have w := f.1.le_x g h
  rcases le_total b p with l|l
  · apply peak_left g h w
    linarith [diagonal_step f g h ab le_rfl,peak_side v h.1 l]
  rcases le_total p a with r|r
  · have z : C a b-(a+b-1) ≤ (1-a)/8 := by
      linarith [diagonal_step f g h le_rfl ab,peak_back u g.2 r]
    have z' := peak_left h.reflect g.reflect (by linarith : C a b-(a+b-1) ≤ 1-b) z
    unfold testPlane at z' ⊢
    linarith
  · have e : 7/15 ≤ peakGap p p := by
      unfold peakGap
      simp only [le_min_iff]
      constructor <;> constructor <;> linarith
    apply plane_across (h := 7/15) (by norm_num) (by norm_num) g _ w
    · linarith [diagonal_step f g h r l]
    · unfold testPlane
      linarith [sq_nonneg (a-4/15)]

/-- Two scalar readings consistent with a shared observation. -/
def Ambiguous (q r : ℝ → ℝ) (ε : ℝ) (t : ℝ) : Prop :=
  |inputDiagonal q t - inputDiagonal r t| ≤ 2*ε

def Separated (q r : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ x y, UnitPt x ∧ UnitPt y ∧ commonBound q x y+d ≤ commonBound r x y

theorem peak_pair (s : Fin m → ℝ) (e : 0 ≤ ε) (u : ε ≤ 1/8) :
    ∃ q r, Tent q ∧ Tent r ∧ (∀ i, Ambiguous q r ε (s i)) ∧
      Separated q r (44/137*(2*ε+7/(240*(m+1:ℝ)))) := by
  let d : ℝ := 1/(30*(m+1:ℝ))
  have d0 : 0 < d := by unfold d; positivity
  have d1 : d ≤ 1/30 := by
    unfold d
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) m)])
  obtain ⟨a,b,l,r,g,w⟩ := empty_interval (a := 7/15) (b := 8/15) s (show 0 < 2*d by linarith)
    (by unfold d; field_simp; norm_num)
  let p := (a+b)/2
  have i : 7/15 ≤ p := by unfold p; linarith
  have j : p ≤ 8/15 := by unfold p; linarith
  let z := 2*ε+7/8*d
  have z0 : 0 ≤ z := by unfold z; positivity
  have z1 : z ≤ 7/15 := by unfold z; linarith
  have t := peak_tent i j
  have k := t.clipped (sub_nonneg.mpr z1)
  refine ⟨_,_,t,k,?_,?_⟩
  · intro v
    have o : peakGap p (s v) ≤ 7/15-7/8*d := by
      apply le_trans (min_le_right _ _)
      rcases w v with f|f
      · apply le_trans (min_le_left _ _)
        unfold p
        linarith
      · apply le_trans (min_le_right _ _)
        unfold p
        linarith
    unfold Ambiguous inputDiagonal trimGap z
    rw [abs_le]
    rcases le_total (peakGap p (s v)) (7/15-(2*ε+7/8*d)) with f|f
    · rw [min_eq_left f]
      constructor <;> linarith
    · rw [min_eq_right f]
      constructor <;> linarith
  · have g₁ : UnitPt (4/15) := by norm_num [UnitPt]
    have g₂ : UnitPt (11/15-z) := by constructor <;> linarith
    have b₁ := k.saturated g₁ g₂ (by linarith) (by
      intro v _ _ _
      exact le_trans (min_le_right _ _) (by linarith))
    refine ⟨_,_,g₁,g₂,?_⟩
    rw [b₁,show 7/(240*(m+1:ℝ))=7/8*d by unfold d; field_simp; ring]
    have a₁ := peak_upper i j g₁ g₂
    unfold testPlane z at a₁
    linarith only [a₁]

end CommonBounds
