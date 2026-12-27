module

public import FourChannels.Decision

@[expose] public section
noncomputable section

namespace FourChannels

abbrev Point (d : ℕ) := Quad (Word (Fin d) (depth d))

def checks (d : ℕ) : List (Point d) := Finset.univ.toList

theorem comparisons (d : ℕ) : (checks d).length = d ^ (4 * depth d) := by
  rw [checks,Finset.length_toList,Finset.card_univ,quad_card,Fintype.card_fun]
  simp [← pow_mul,mul_comm]

variable {d : ℕ} [NeZero d] {T : Table (Fin d)}

def violated (T : Table (Fin d)) (x : Point d) : Bool :=
  decide (power T (depth d) (x.map (tick d)) ≠ power T (depth d) x)

/-- For an exact scalar oracle a failed test can be returned at its first occurrence. -/
def scan (T : Table (Fin d)) := (checks d).find? (violated T)

theorem scan_iff (hd : 2 ≤ d) (h : Channel T) : scan T = none ↔ Listed T := by
  rw [← cyclic_iff_four hd h]
  simp [scan,List.find?_eq_none,checks,violated,Passes,Covariant]

theorem first_failure {x : Point d} (f : scan T = some x) :
    (∏ l, T (x.map fun w => tick d w l)) ≠ (∏ l, T (x.map fun w => w l)) ∧
    ∃ pre post : List (Point d), checks d = pre ++ x :: post ∧
      pre.length + 1 ≤ d^(4*depth d) ∧
      ∀ y ∈ pre, power T (depth d) (y.map (tick d)) = power T (depth d) y := by
  obtain ⟨h,pre,post,e,v⟩ := List.find?_eq_some_iff_append.mp f
  refine ⟨of_decide_eq_true h,pre,post,e,?_,?_⟩
  · rw [← comparisons,e,List.length_append,List.length_cons]
    omega
  · simpa [violated] using v

theorem all_products (hd : 2 ≤ d) (h : Channel T) :
    (∀ x : Point d, (∏ l, T (x.map fun w => tick d w l)) = ∏ l, T (x.map fun w => w l))
      ↔ Listed T := cyclic_iff_four hd h

/-- Reversing the successor never changes acceptance. -/
theorem reverse_iff (T : Table (Fin d)) :
    Covariant (power T (depth d)) (tick d)⁻¹ ↔ Passes T := by
  constructor
  · intro h
    have b := (symmetry (power T (depth d))).inv_mem (x := (tick d)⁻¹) h
    rwa [inv_inv] at b
  · intro h
    exact (symmetry _).inv_mem h

end FourChannels
