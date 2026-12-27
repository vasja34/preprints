module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A single window in the local comparison, with directed lengths computed
by differences of a bounded valuation. The product and diagonal live in
a separate lattice. The column transfer compares increments, never meets. -/
namespace History
noncomputable section

inductive Row where
  | ref | x | y | z
  deriving DecidableEq, Repr
open Row

inductive Panel where
  | empty | x | y | z | xy | xz | yz | xyz
  deriving DecidableEq, Repr

def rows : Panel → List Row
  | .empty => [ref]
  | .x => [ref, x]
  | .y => [ref, y]
  | .z => [ref, z]
  | .xy => [ref, x, y]
  | .xz => [ref, x, z]
  | .yz => [ref, y, z]
  | .xyz => [ref, x, y, z]

variable {E : Type*} [Lattice E] [OrderTop E]

structure Measure (E : Type*) [Lattice E] [OrderTop E] where
  d : E → ℝ
  unit : d ⊤ = 1
  mono : Monotone d
  positive : ∀ a, 0 ≤ d a
  modular : ∀ a b, d (a ⊔ b) + d (a ⊓ b) = d a + d b

def meet (u : Row → E) : List Row → E
  | [] => ⊤
  | r :: rs => u r ⊓ meet u rs

def q (d : Measure E) (u : Row → E) (rs : List Row) := d.d (meet u rs)

def missing (d : Measure E) (u : Row → E) (k i : ℕ) (rs : List Row) : ℝ :=
  k * ((rs.take i).map (fun r => 1 - d.d (u r))).sum

/-- A column is a diagonal, and cutting one of its coordinates restricts
its input by that mark. This restriction law concerns the named coordinate conditions. -/
structure FieldRows (d : Measure E) (u : Row → E) (F : Type*) [Lattice F] [OrderTop F] where
  rank : F → ℝ
  modular : ∀ a b, rank (a ⊔ b) + rank (a ⊓ b) = rank a + rank b
  coord : Row → F
  diag : E → F
  preserve : ∀ s, rank (diag s) = d.d s
  restrict : ∀ s r, diag s ⊓ coord r = diag (s ⊓ u r)

variable {F : Type*} [Lattice F] [OrderTop F]
variable {d : Measure E} {u : Row → E}

theorem diagonal_meet (f : FieldRows d u F) (rs : List Row) (s : E) :
    f.diag s ⊓ meet f.coord rs = f.diag (s ⊓ meet u rs) := by
  induction rs generalizing s with
  | nil => simp [meet]
  | cons r rs ih => rw [meet, meet, ← inf_assoc, f.restrict, ih, inf_assoc]

theorem field_gain (f : FieldRows d u F) (rs : List Row) :
    f.rank (meet f.coord rs ⊔ f.diag ⊤) - f.rank (meet f.coord rs) = 1 - q d u rs := by
  have h := f.modular (meet f.coord rs) (f.diag ⊤)
  rw [inf_comm, diagonal_meet, top_inf_eq, f.preserve, f.preserve, d.unit] at h
  unfold q
  linarith

/-- All row products are in the quotient by the k-th floor. The band is its
last layer. Empty suffixes correspond to unrestricted products. The transfer
is the comparison for [I,1] minus that for I on the same inputs. -/
structure Window (f : FieldRows d u F) (B : Type*) [Lattice B] (k : ℕ) (rs : List Row) where
  mass : B → ℝ
  modular : ∀ a b, mass (a ⊔ b) + mass (a ⊓ b) = mass a + mass b
  filled : ℕ → B
  grows : Monotone filled
  step : ∀ i, mass (filled (i+1)) - mass (filled i) =
    k * (match rs[i]? with | some r => 1 - d.d (u r) | none => 0)
  band : B
  column : B
  inside : column ≤ band
  transfer : ∀ i, mass ((filled i ⊓ band) ⊔ column) - mass (filled i ⊓ band) =
    f.rank (meet f.coord (rs.drop i) ⊔ f.diag ⊤) - f.rank (meet f.coord (rs.drop i))

variable {B : Type*} [Lattice B] {f : FieldRows d u F} {k : ℕ} {rs : List Row}

theorem band_gain (w : Window f B k rs) (i : ℕ) :
    w.mass (w.filled i ⊔ w.column) - w.mass (w.filled i) = 1 - q d u (rs.drop i) := by
  have a := w.modular (w.filled i) w.column
  have b := w.modular (w.filled i ⊓ w.band) w.column
  rw [inf_assoc, inf_eq_right.mpr w.inside] at b
  have c := w.transfer i
  rw [field_gain] at c
  linarith

theorem prefix_mass (w : Window f B k rs) (i : ℕ) :
    w.mass (w.filled i) - w.mass (w.filled 0) = missing d u k i rs := by
  induction i with
  | zero => simp [missing]
  | succ i ih =>
    have h := w.step i
    unfold missing at ih ⊢
    by_cases hi : i < rs.length
    · rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, mul_add]
      rw [List.getElem?_eq_getElem hi] at h
      dsimp at h
      linarith
    · have le := le_of_not_gt hi
      rw [List.getElem?_eq_none le] at h
      simp only [mul_zero] at h
      rw [List.take_of_length_le le] at ih
      rw [List.take_of_length_le (le.trans (Nat.le_succ _))]
      linarith

/-- Active means that the last column has arrived and has survived truncation. -/
def observed (w : Window f B k rs) (i : ℕ) (active : Bool) : ℝ :=
  let raw := if active then w.filled 0 ⊔ w.column else w.filled 0
  w.mass (w.filled i ⊔ raw) - w.mass raw

theorem suffix_rule (w : Window f B k rs) (i : ℕ) (active : Bool) :
    observed w i active = missing d u k i rs +
      if active then q d u rs - q d u (rs.drop i) else 0 := by
  have le := w.grows (Nat.zero_le i)
  cases active
  · simp only [observed, Bool.false_eq_true, ite_false, sup_eq_left.mpr le, add_zero]
    exact prefix_mass w i
  · simp only [observed, ite_true, ← sup_assoc, sup_eq_left.mpr le]
    have h := band_gain w 0
    rw [List.drop_zero] at h
    linarith [prefix_mass w i, band_gain w i]

theorem delay (h k : ℕ) (hk : 1 ≤ k) (kh : k ≤ h) :
    (3^k ∣ (3:ℕ)^h) ∧ (¬ 3^k ∣ (3:ℕ)^(h-1) ↔ k = h) := by
  have pos : 1 < (3:ℕ) := by decide
  rw [Nat.pow_dvd_pow_iff_le_right pos, Nat.pow_dvd_pow_iff_le_right pos]
  omega

end
end History
