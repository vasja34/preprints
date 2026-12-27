module

public import History.Layer

@[expose] public section

/-! Geometric data on a single marked fibre. The independent and parity
calibrations are separate, and do not assume a joint probability model. -/
namespace History
noncomputable section
open Row
variable {E : Type*} [Lattice E] [OrderTop E] {d : Measure E}

/-- Two lower estimates exhaust the available mass. -/
theorem split_exact (d : Measure E) (S V W : E) (a b : ℝ)
    (opp : d.d (V ⊓ W) = 0) (total : a + b = d.d S)
    (h : a ≤ d.d (S ⊓ V)) (g : b ≤ d.d (S ⊓ W)) : d.d (S ⊓ V) = a := by
  have hj := d.mono (sup_le (inf_le_left (a := S) (b := V)) (inf_le_left (b := W)))
  have hi : (S ⊓ V) ⊓ (S ⊓ W) ≤ V ⊓ W :=
    le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  linarith [d.modular (S ⊓ V) (S ⊓ W), d.mono hi]

theorem common_lower (d : Measure E) (H X Y Z : E) :
    d.d (H ⊓ X) + d.d (H ⊓ Y) + d.d (H ⊓ Z) - 2 * d.d H ≤ d.d (X ⊓ (Y ⊓ Z)) := by
  have a : (H ⊓ Y) ⊔ (H ⊓ Z) ≤ H := sup_le inf_le_left inf_le_left
  have b : (H ⊓ X) ⊔ ((H ⊓ Y) ⊓ (H ⊓ Z)) ≤ H :=
    sup_le inf_le_left (inf_le_left.trans inf_le_left)
  have c : (H ⊓ X) ⊓ ((H ⊓ Y) ⊓ (H ⊓ Z)) ≤ X ⊓ (Y ⊓ Z) :=
    le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right)))
  linarith [d.mono a, d.mono b, d.mono c, d.modular (H ⊓ Y) (H ⊓ Z),
    d.modular (H ⊓ X) ((H ⊓ Y) ⊓ (H ⊓ Z))]

structure Cuts (d : Measure E) (p : ℝ) where
  u : Row → E
  single : ∀ r, d.d (u r) = if r = ref then 1/2 else p
  rx : d.d (u ref ⊓ u x) = 0
  rz : d.d (u ref ⊓ u z) = 0
  ry : d.d (u ref ⊓ u y) = p / 2
  xy : d.d (u x ⊓ u y) = p^2
  xz : d.d (u x ⊓ u z) = p^2
  yz : d.d (u y ⊓ u z) = p^2

variable {p : ℝ}
def triple (C : Cuts d p) := d.d (C.u x ⊓ (C.u y ⊓ C.u z))

theorem triple_upper (C : Cuts d p) : triple C ≤ p^2 := by
  unfold triple
  exact (d.mono inf_le_right).trans_eq C.yz

/-- The extra mark is the transported opposite in the independent chart. -/
structure Split (C : Cuts d p) where
  other : E
  opp : d.d (C.u x ⊓ other) = 0
  plus : p^2 * p ≤ d.d ((C.u y ⊓ C.u z) ⊓ C.u x)
  minus : p^2 * (1-p) ≤ d.d ((C.u y ⊓ C.u z) ⊓ other)

theorem independent (C : Cuts d p) (s : Split C) : triple C = p^3 := by
  unfold triple
  rw [inf_comm, split_exact d _ _ _ _ _ s.opp (by rw [C.yz]; ring) s.plus s.minus]
  ring

/-- Pairwise losses inside the same comparison mark. -/
structure Comparison (C : Cuts d p) (b l : ℝ) where
  H : E
  mass : d.d H = b
  loss : ∀ r, r ≠ ref → b - d.d (H ⊓ C.u r) ≤ l

theorem guarantee (C : Cuts d p) {b l : ℝ} (s : Comparison C b l) :
    b - 3*l ≤ triple C := by
  unfold triple
  linarith [s.mass, s.loss x (by decide), s.loss y (by decide), s.loss z (by decide),
    common_lower d s.H (C.u x) (C.u y) (C.u z)]

theorem parabola (b : ℝ) :
    b - 3 * (b^2 / 2) = 1/6 - 3/2 * (b - 1/3)^2 := by ring

theorem best_cut (b : ℝ) : b - 3 * (b^2 / 2) ≤ 1/6 := by
  rw [parabola]
  nlinarith [sq_nonneg (b - 1/3)]

theorem parity (C : Cuts d (1/2)) (s : Comparison C (1/3) (1/18)) :
    1/6 ≤ triple C := by linarith [guarantee C s]

theorem anchored_zero (C : Cuts d p) (r : Row) (rs : List Row)
    (hr : d.d (C.u ref ⊓ C.u r) = 0) : q d C.u (ref :: r :: rs) = 0 := by
  have le : meet C.u (ref :: r :: rs) ≤ C.u ref ⊓ C.u r :=
    inf_le_inf_left _ inf_le_left
  exact le_antisymm ((d.mono le).trans_eq hr) (d.positive _)

theorem last_zero (C : Cuts d p) : q d C.u [ref,y,z] = 0 := by
  have le : meet C.u [ref,y,z] ≤ C.u ref ⊓ C.u z :=
    inf_le_inf_left _ (inf_le_right.trans inf_le_left)
  exact le_antisymm ((d.mono le).trans_eq C.rz) (d.positive _)

theorem anchor (C : Cuts d p) (J : Panel) :
    q d C.u (rows J) = (match J with | .empty => 1/2 | .y => p/2 | _ => 0) := by
  cases J
  · simp [q, meet, rows, C.single]
  · exact anchored_zero C x [] C.rx
  · simp [q, meet, rows, C.ry]
  · exact anchored_zero C z [] C.rz
  · exact anchored_zero C x [y] C.rx
  · exact anchored_zero C x [z] C.rx
  · exact last_zero C
  · exact anchored_zero C x [y,z] C.rx

theorem shorter (C D : Cuts d p) (J : Panel) (i : ℕ) (small : ¬(J = .xyz ∧ i = 1)) :
    q d C.u ((rows J).drop i) = q d D.u ((rows J).drop i) := by
  cases i with
  | zero => rw [List.drop_zero, anchor, anchor]
  | succ i =>
    by_cases big : 4 ≤ i + 1
    · have len : (rows J).length ≤ 4 := by cases J <;> decide
      rw [List.drop_eq_nil_of_le (len.trans big)]
      rfl
    have lim : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases lim with rfl|rfl|rfl <;> cases J <;>
      simp_all [rows, q, meet, C.single, D.single, C.xy, D.xy, C.xz, D.xz, C.yz, D.yz]

end
end History
