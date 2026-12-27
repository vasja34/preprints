module

public import History.Observation

@[expose] public section

namespace History
noncomputable section
open Row
variable {E F B : Type} [Lattice E] [OrderTop E] [Lattice F] [OrderTop F]
  [Lattice B] {d : Measure E} {h : ℕ}

theorem bare_total (C : Cuts d (1/2)) {f : FieldRows d C.u F} (w : Window f B h [x,y,z]) :
    observed w 4 true = 3*(h:ℝ)/2 - 1 + triple C := by
  rw [suffix_rule]
  simp [missing, C.single, q, meet, d.unit, triple]
  ring

theorem same_total {p : ℝ} (C D : Run d p) {a : Address} (ok : valid h a)
    (total : a.i = a.j) : read C h a = read D h a := by
  apply blind C D ok
  intro e
  rw [e] at total
  simp [key] at total

theorem single_error (S : Baseline d) (ab : Bool) (hh : 2 ≤ h) (z : ℝ)
    (err : |z - (if ab then read S.A h (key h) else read S.B h (key h))| < 1/48) :
    ((h:ℝ)/2 - z < 7/48 ↔ ab = true) ∧ (h:ℝ)/2 - z ≠ 7/48 := by
  cases ab <;> simp only [abs_lt, Bool.false_eq_true, ite_false, ite_true, iff_false,
    iff_true, key_value _ hh, independent _ S.chart] at * <;> constructor <;> linarith [parity _ S.cmp]

theorem aligned_gap (S : Baseline d) (T : Pair d (1/8)) (hh : 2 ≤ h) :
    43/1536 ≤ pool S T false true h (key h) - pool S T true true h (key h) := by
  linarith [pooled_gap S T hh]

/-- Each additional row can contribute at most its mass outside H. -/
theorem outside_gain (d : Measure E) {H V : E} (incl : H ≤ V) (U : E) :
    d.d (V ⊔ U) ≤ d.d V + d.d U - d.d (H ⊓ U) := by
  linarith [d.modular V U, d.mono (inf_le_inf_right U incl)]

/-- Dual common-cut estimate. A second mass for the auxiliary cut is
essential. The calibration used for the decoder only specifies 1/3. -/
theorem union_bound (C : Cuts d (1/2)) (s : Comparison C (2/3) (2/9)) :
    d.d (C.u x ⊔ C.u y ⊔ C.u z) ≤ 5/6 := by
  have hx := outside_gain d (le_refl s.H) (C.u x)
  have hy := outside_gain d (show s.H ≤ s.H ⊔ C.u x from le_sup_left) (C.u y)
  have hz := outside_gain d (show s.H ≤ s.H ⊔ C.u x ⊔ C.u y from
    le_sup_left.trans le_sup_left) (C.u z)
  have h := d.mono (show C.u x ⊔ C.u y ⊔ C.u z ≤ s.H ⊔ C.u x ⊔ C.u y ⊔ C.u z from
    sup_le_sup (sup_le_sup le_sup_right le_rfl) le_rfl)
  have ex := C.single x
  have ey := C.single y
  have ez := C.single z
  norm_num at ex ey ez
  linarith [s.mass, s.loss x (by decide), s.loss y (by decide), s.loss z (by decide)]

theorem finite_obstruction (C : Cuts d (1/2)) (axes : d.d (C.u x ⊔ C.u y ⊔ C.u z) = 11/12) :
    ¬ Nonempty (Comparison C (2/3) (2/9)) := by
  rintro ⟨cmp⟩
  linarith [union_bound C cmp]

end
end History
