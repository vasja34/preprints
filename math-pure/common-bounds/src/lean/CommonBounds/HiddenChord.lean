module

public import CommonBounds.ArcGap

/-! # A hidden secant which changes the least cover -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {m : ℕ} {a b t : ℝ}

def secantDen (a b : ℝ) := (4-3*a)*(4-3*b)
def addedLine (a b t : ℝ) := (4*t-3*a*b)/secantDen a b
def alteredArc (a b t : ℝ) := min (arcGap t) (t-addedLine a b t)

theorem secant_bounds (l : 0 ≤ a) (u : a ≤ b) (r : b ≤ 2/3) :
    4 ≤ secantDen a b ∧ secantDen a b ≤ 16 := by
  unfold secantDen
  constructor <;> nlinarith

theorem altered_chord (l : 0 ≤ a) (u : a ≤ b) (r : b ≤ 2/3) : Tent (alteredArc a b) where
  bend := by
    intro x y z i j k h
    have p : Chord (fun t => t-addedLine a b t) x y z := by
      unfold Chord addedLine
      exact le_of_eq (by ring)
    exact (arc_tent.bend i j k h).infimum p j k
  pos := by
    intro t i
    have k := (secant_bounds l u r).1
    refine le_min (arc_tent.pos i) (sub_nonneg.mpr ?_)
    unfold addedLine
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left k i.1,mul_nonneg l (l.trans u)]
  cap := fun _ i => (min_le_left _ _).trans (arc_tent.cap i)
  edge := fun _ i => (min_le_left _ _).trans (arc_tent.edge i)

theorem arc_unchanged (l : 0 ≤ a) (u : a ≤ b) (r : b ≤ 2/3)
    (i : UnitPt t) (h : t ≤ a ∨ b ≤ t) :
    inputDiagonal (alteredArc a b) t = inputDiagonal arcGap t := by
  have k := (secant_bounds l u r).1
  have z : 0 ≤ (t-a)*(t-b) := by
    rcases h with w|w
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have f : addedLine a b t ≤ t/(4-3*t) := by
    unfold addedLine
    rw [div_le_div_iff₀ (by linarith) (arc_positive i)]
    unfold secantDen
    linarith only [z]
  have s : arcGap t ≤ t-addedLine a b t := le_trans (min_le_left _ _) (sub_le_sub_left f t)
  unfold inputDiagonal alteredArc
  rw [min_eq_left s]

theorem line_loss (l : 0 ≤ a) (u : a ≤ b) (r : b ≤ 2/3) :
    Separated arcGap (alteredArc a b) (3*(b-a)^2/80) := by
  let y := (a+b)/2
  let x := addedLine a b y
  obtain ⟨w,k⟩ := secant_bounds l u r
  have wp : 0 < secantDen a b := by linarith
  have f := altered_chord l u r
  have j : UnitPt y := by unfold y; constructor <;> linarith
  have o : x ≤ y := sub_nonneg.mp ((f.pos j).trans (min_le_right _ _))
  have i : UnitPt x := by
    refine ⟨div_nonneg ?_ wp.le,o.trans j.2⟩
    unfold y
    nlinarith
  have top := f.saturated i j o (by
    intro z _ _ zy
    apply le_trans (min_le_right _ _)
    have h : x-addedLine a b z ≤ y-z := by
      unfold x addedLine
      rw [← sub_div,div_le_iff₀ wp]
      linarith only [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr zy)]
    linarith only [h])
  have e : x-testPlane (1/5) x y = 3*(b-a)^2/(5*secantDen a b) := by
    unfold testPlane x addedLine y
    field_simp
    unfold secantDen
    ring
  have z : 3*(b-a)^2/80 ≤ 3*(b-a)^2/(5*secantDen a b) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine ⟨_,_,i,j,?_⟩
  rw [top]
  linarith only [z,e,arc_upper i j]

theorem arc_pair (s : Fin m → ℝ) (i : ∀ j, UnitPt (s j)) :
    ∃ q, Tent q ∧ (∀ j, inputDiagonal q (s j) = inputDiagonal arcGap (s j)) ∧
      Separated arcGap q (1/(60*(m+1:ℝ)^2)) := by
  obtain ⟨a,b,l,r,g,w⟩ := empty_interval (a := 0) (b := 2/3) s
    (show 0 < 2/(3*(m+1:ℝ)) by positivity) (by field_simp; linarith)
  have u : a ≤ b := sub_nonneg.mp (g.ge.trans' (by positivity))
  have z := line_loss l u r
  rw [g,show 3*(2/(3*(m+1:ℝ)))^2/80 = 1/(60*(m+1:ℝ)^2) by field_simp; ring] at z
  exact ⟨_,altered_chord l u r,fun j => arc_unchanged l u r (i j) (w j),z⟩

end CommonBounds
