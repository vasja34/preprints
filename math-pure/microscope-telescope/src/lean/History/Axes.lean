module

public import History.Law
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! A finite measure on five labels. In order they are X, Y, Z in B,
Z in A, and a tag for the central comparison. These axes describe
coordinate subspaces, not the eight words. -/
namespace History
noncomputable section
open Level

def event {α : Type} [Fintype α] (w : α → ℝ) (f : α → Bool) : ℝ :=
  ∑ i, if f i then w i else 0

def allLevels (_ : Level) := true

def volume (w : Weights) (a b c : Level → Bool) :=
  ∑ i, ∑ j, ∑ k, if (a i && b j && c k) then atom w i j k else 0

variable {p t : ℝ} {w : Weights}

theorem marginal_size (p : ℝ) (u : Bool) :
    event (marginal p) (present u) = sizeAt p u := by
  cases u <;> simp [event, sum_levels, present, central, marginal, sizeAt]

theorem marginal_total (p : ℝ) : event (marginal p) allLevels = 1 := by
  simp [event, sum_levels, marginal, allLevels]
  ring

theorem volume_pair (law : Joint p t w) (a b : Level → Bool) :
    volume w a b allLevels = event (marginal p) a * event (marginal p) b := by
  unfold volume event
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases ha : a i <;> cases hb : b j <;> simp [allLevels, law.pair]

theorem volume_rotate (w : Weights) (a b c : Level → Bool) :
    volume w a b c = volume w b c a := by
  unfold volume
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [(atom_symm w i j k).1, (atom_symm w j i k).2]
  simp only [Bool.and_eq_true]
  simp [and_assoc, and_comm]

theorem volume_flag (law : Joint p t w) (u : Bool) :
    volume w (present u) (present u) (present u) = if u then t else 1/6 := by
  cases u <;> simp [volume, present, central, sum_levels, atom] <;> linarith [law.low, law.upper]

/-- Membership in the central question or in its complement. -/
def side (b : Bool) (i : Level) := central i == b

theorem side_mass (p : ℝ) (b : Bool) :
    event (marginal p) (side b) = 1/2 := by
  cases b <;> simp [event, sum_levels, marginal, side, central]

theorem volume_halves (law : Joint p t w) (a : Level → Bool) (x z : Bool) :
    volume w (side x) a (side z) = volume w (side (!x)) a (side (!z)) := by
  have left := volume_pair law (side x) a
  have right := volume_pair law a (side (!z))
  rw [side_mass] at left right
  rw [← volume_rotate w allLevels] at right
  have split (b : Level → Bool) : volume w b a allLevels =
      volume w b a (side z) + volume w b a (side (!z)) := by
    unfold volume
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    cases z <;> cases k <;> simp [side, central, allLevels]
  have second : volume w allLevels a (side (!z)) =
      volume w (side x) a (side (!z)) + volume w (side (!x)) a (side (!z)) := by
    unfold volume
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    cases x <;> cases i <;> simp [side, central, allLevels]
  linarith [split (side x)]

abbrev Axis := Level × Level × Level × Level × Bool

def axisWeight (w : Weights) (p : ℝ) (v : Axis) :=
  atom w v.1 v.2.1 v.2.2.1 * marginal p v.2.2.2.1 *
    if v.2.2.2.2 then (2:ℝ)/3 else 1/3

theorem axis_nonneg (law : Joint p t w) (hp : 0 ≤ p) (half : p ≤ 1/2)
    (v : Axis) : 0 ≤ axisWeight w p v := by
  have pos : 0 ≤ marginal p v.2.2.2.1 := by
    cases v.2.2.2.1 <;> simp only [marginal] <;> linarith
  unfold axisWeight
  exact mul_nonneg (mul_nonneg (law.positive _ _ _) pos) (by split <;> norm_num)

def rectangle (a b c e : Level → Bool) (v : Axis) :=
  a v.1 && b v.2.1 && c v.2.2.1 && e v.2.2.2.1

theorem box_mass (w : Weights) (p : ℝ) (a b c e : Level → Bool) :
    event (axisWeight w p) (rectangle a b c e) = volume w a b c * event (marginal p) e := by
  unfold event volume
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool]
  dsimp only [axisWeight,rectangle]
  by_cases on : (a i && b j && c k) = true <;> by_cases last : e l = true <;>
    simp only [Bool.and_eq_true] at on ⊢ <;> simp [on, last]
  ring

theorem axis_total (law : Joint p t w) : ∑ v, axisWeight w p v = 1 := by
  have h := box_mass w p allLevels allLevels allLevels allLevels
  rw [volume_pair law, marginal_total] at h
  simpa [event,rectangle,allLevels] using h

/-- Labels to be paired. The Y level is preserved exactly. -/
abbrev Label := Level × Bool × Bool × Bool

def label (a : Axis) : Label :=
  (a.2.1, central a.1, central a.2.2.1, central a.2.2.2.1)

def exchange (l : Label) : Label := (l.1, !l.2.1, !l.2.2.1, !l.2.2.2)

theorem exchange_twice (l : Label) : exchange (exchange l) = l := by
  simp [exchange]

theorem label_mass (w : Weights) (p : ℝ) (l : Label) :
    event (axisWeight w p) (fun a => label a == l) =
    volume w (side l.2.1) (fun j => j == l.1) (side l.2.2.1) * (1/2) := by
  rw [← side_mass p l.2.2.2, ← box_mass]
  congr 1
  funext a
  apply Bool.eq_iff_iff.mpr
  rcases l with ⟨_,_,_,_⟩
  simp [label, rectangle, side, and_assoc, and_comm]

theorem equal_labels (law : Joint p t w) (l : Label) :
    event (axisWeight w p) (fun a => label a == l) =
    event (axisWeight w p) (fun a => label a == exchange l) := by
  rw [label_mass, label_mass, volume_halves law]
  rfl

/-- At the centre H contains the triple and two thirds of each
pair-only sector. -/
def insideAux (x y z tag : Bool) :=
  (x && y && z) || (tag && ((x && y) || (y && z) || (x && z)))

def auxiliary (a : Axis) :=
  insideAux (central a.1) (central a.2.1) (central a.2.2.1) a.2.2.2.2

def positiveMark (independentSide raised : Bool) (r : Row) (a : Axis) :=
  match r with
  | .ref => false
  | .x => present raised a.1
  | .y => present raised a.2.1
  | .z => present raised (if independentSide then a.2.2.2.1 else a.2.2.1)

theorem aux_formula (f : Bool → Bool → Bool → Bool → Bool) (p : ℝ) (w : Weights) :
    event (axisWeight w p) (fun a =>
      f (central a.1) (central a.2.1) (central a.2.2.1) a.2.2.2.2) =
    ∑ i, ∑ j, ∑ k,
      atom w i j k * ((if f (central i) (central j) (central k) true then 2/3 else 0) +
                      (if f (central i) (central j) (central k) false then 1/3 else 0)) := by
  unfold event
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only [axisWeight]
  simp only [sum_levels, Fintype.sum_bool, marginal]
  by_cases h : f (central i) (central j) (central k) true = true <;>
    by_cases g : f (central i) (central j) (central k) false = true <;>
    simp [h, g] <;> ring

theorem pair_only (law : Joint p t w) : w.omm + 2*w.omh + w.ohh = 1/12 := by
  have h := volume_pair law central central
  have e : event (marginal p) central = 1/2 := marginal_size p false
  rw [e] at h
  simp [volume, sum_levels, atom, central, allLevels] at h
  linarith [law.low]

theorem aux_size (law : Joint p t w) : event (axisWeight w p) auxiliary = 1/3 := by
  refine (aux_formula insideAux p w).trans ?_
  simp [sum_levels, atom, central, insideAux]
  linarith [law.low, pair_only law]

theorem aux_overlap (law : Joint p t w) (r : Row) (pos : r ≠ .ref) :
    event (axisWeight w p) (fun a => auxiliary a && positiveMark false false r a) = 5/18 := by
  cases r
  · exact (pos rfl).elim
  · refine (aux_formula (fun x y z b => insideAux x y z b && x) p w).trans ?_
    simp [sum_levels, atom, central, insideAux]
    linarith [law.low, pair_only law]
  · refine (aux_formula (fun x y z b => insideAux x y z b && y) p w).trans ?_
    simp [sum_levels, atom, central, insideAux]
    linarith [law.low, pair_only law]
  · refine (aux_formula (fun x y z b => insideAux x y z b && z) p w).trans ?_
    simp [sum_levels, atom, central, insideAux]
    linarith [law.low, pair_only law]

/-- The third mark in A has a separate independent label. -/
theorem row_mass (law : Joint p t w) (sideA u : Bool) (r : Row) (pos : r ≠ .ref) :
    event (axisWeight w p) (positiveMark sideA u r) = sizeAt p u := by
  cases r
  · exact (pos rfl).elim
  · have h := box_mass w p (present u) allLevels allLevels allLevels
    rw [volume_pair law, marginal_size, marginal_total] at h
    simpa [event, rectangle, allLevels, positiveMark] using! h
  · have h := box_mass w p allLevels (present u) allLevels allLevels
    rw [volume_pair law, marginal_size, marginal_total] at h
    simpa [event, rectangle, allLevels, positiveMark] using! h
  · cases sideA
    · have h := box_mass w p allLevels allLevels (present u) allLevels
      rw [volume_rotate, volume_pair law, marginal_size, marginal_total] at h
      simpa [event, rectangle, allLevels, positiveMark] using h
    · have h := box_mass w p allLevels allLevels allLevels (present u)
      rw [volume_pair law, marginal_total, marginal_size] at h
      simpa [event, rectangle, allLevels, positiveMark] using h

theorem xy_mass (law : Joint p t w) (b u v : Bool) :
    event (axisWeight w p) (fun a => positiveMark b u .x a && positiveMark b v .y a) =
    sizeAt p u * sizeAt p v := by
  have h := box_mass w p (present u) (present v) allLevels allLevels
  rw [volume_pair law, marginal_size, marginal_size, marginal_total] at h
  simpa [event, rectangle, allLevels, positiveMark] using h

theorem xz_mass (law : Joint p t w) (b u v : Bool) :
    event (axisWeight w p) (fun a => positiveMark b u .x a && positiveMark b v .z a) =
    sizeAt p u * sizeAt p v := by
  cases b
  · have h := box_mass w p (present u) allLevels (present v) allLevels
    rw [volume_rotate, volume_rotate, volume_pair law, marginal_size, marginal_size, marginal_total] at h
    simpa [event, rectangle, allLevels, positiveMark, mul_comm] using h
  · have h := box_mass w p (present u) allLevels allLevels (present v)
    rw [volume_pair law, marginal_size, marginal_size, marginal_total] at h
    simpa [event, rectangle, allLevels, positiveMark] using h

theorem yz_mass (law : Joint p t w) (b u v : Bool) :
    event (axisWeight w p) (fun a => positiveMark b u .y a && positiveMark b v .z a) =
    sizeAt p u * sizeAt p v := by
  cases b
  · have h := box_mass w p allLevels (present u) (present v) allLevels
    rw [volume_rotate, volume_pair law, marginal_size, marginal_size, marginal_total] at h
    simpa [event, rectangle, allLevels, positiveMark] using h
  · have h := box_mass w p allLevels (present u) allLevels (present v)
    rw [volume_pair law, marginal_size, marginal_size, marginal_total] at h
    simpa [event, rectangle, allLevels, positiveMark] using h

theorem xyz_mass (law : Joint p t w) (b u : Bool) :
    event (axisWeight w p) (fun a => positiveMark b u .x a &&
      (positiveMark b u .y a && positiveMark b u .z a)) =
    if b then sizeAt p u ^ 3 else if u then t else 1/6 := by
  cases b
  · have h := box_mass w p (present u) (present u) (present u) allLevels
    rw [volume_flag law, marginal_total] at h
    simpa [event, rectangle, allLevels, positiveMark, Bool.and_assoc] using h
  · have h := box_mass w p (present u) (present u) allLevels (present u)
    rw [volume_pair law, marginal_size] at h
    simpa [event, rectangle, allLevels, positiveMark, Bool.and_assoc, pow_succ] using h

end
end History
