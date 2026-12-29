module

public import FlagResolution.Rounding
public import FlagResolution.Chains

/-! # Midpoint scores reproduce an entire conditional lattice table -/

@[expose] public section
noncomputable section
namespace FlagResolution

/-- Changing only the cut fractions that are actually observed. -/
theorem clipped_congr {f g : ℝ → ℝ} {s : Set ℝ} (h : ∀ a ∈ s, f a = g a)
    {i : Query} (hi : i.onSet s) : clipped f i = clipped g i := by
  cases i with
  | A a | B a | C a => exact h _ hi
  | AB a b | CA a b | CB a b => simp only [clipped,h a hi.1,h b hi.2]
  | T c a b => simp only [clipped,h c hi.1,h a hi.2.1,h b hi.2.2]

namespace Scores
variable {m : ℕ} {h a : ℝ}

theorem integral_distance (hh : 0 < h) (hm : 0 < m) (ha : a ∈ grid h) :
    part m (m*h) a = 0 := by
  obtain ⟨z,rfl⟩ := ha
  have e : distance m (m*h) ((z:ℝ)*h) = (z.natAbs:ℝ) := by
    rw [distance,abs_mul,abs_of_pos hh,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    field_simp
  rw [part,cell,e,Nat.floor_natCast,sub_self]

theorem integer_read (hh : 0 < h) (hm : 0 < m) (ha : a ∈ grid h)
    {u : Fin m → ℝ} (hu : valid u) :
    (train (m*h) u).frac a = ramp (m*h) a := by
  have r : 0 < (m:ℝ)*h := by positivity
  by_cases x : (m:ℝ)*h ≤ a
  · rw [upper r hu hm x,ramp_zero r x]
  by_cases y : a ≤ -((m:ℝ)*h)
  · rw [lower r hu y,ramp_one r y]
  have b := lt_of_not_ge x
  have l := lt_of_not_ge y
  have c := abs_lt.mpr ⟨l,b⟩
  have e := frac_units r hm c hu
  have g := base_balance m (m*h) a
  have t := integral_distance hh hm ha
  have v := (hu (bucket r hm c)).1
  have z : (hit a (part m (m*h) a) (u (bucket r hm c)):ℝ) =
      chance a (part m (m*h) a) := by
    rw [t]
    simp [hit,chance,not_le.mpr v,v.le]
  rw [z] at e
  rw [ramp_mid r l.le b.le,line]
  apply mul_left_cancel₀ (by positivity : 2*(m:ℝ) ≠ 0)
  rw [e,add_assoc,g]
  field_simp
  ring

def middle (m : ℕ) : Fin m → ℝ := fun _ => 1/2
theorem middle_valid (m : ℕ) : valid (middle m) := fun _ => by norm_num [middle]

end Scores

open Scores

/-- The atom indexed by k has dimension 2(k+1). -/
def radius (h : ℝ) (k : ℕ) := ((k:ℝ)+1)*h

def atom (K : Type) [Field K] (h : ℝ) (k : ℕ) :=
  Poly.draw K (by omega : 0 < 2*(k+1)) (train (radius h k) (middle (k+1)))

theorem atom_dim (K : Type) [Field K] (h : ℝ) (k : ℕ) :
    (atom K h k).dim = 2*(k+1) := Poly.draw_dim _ _ _

theorem atom_read (K : Type) [Field K] {h : ℝ} (hh : 0 < h)
    (k : ℕ) {i : Query} (hi : i.onSet (grid h)) :
    (atom K h k).read i = flat (ramp (radius h k)) i := by
  rw [atom,Poly.read,← ramp_table (by unfold radius; positivity)]
  apply clipped_congr _ hi
  intro a ha
  have e : radius h k = ((k+1:ℕ):ℝ)*h := by simp [radius]
  rw [e]
  exact integer_read hh (by omega) ha (middle_valid _)

end FlagResolution
