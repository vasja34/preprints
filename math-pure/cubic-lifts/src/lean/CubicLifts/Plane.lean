module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

/-! Affine equations in fixed short coordinates. The same pair type represents a
point, a coefficient pair or a linear form, depending on its argument position. -/

@[expose] public section
namespace CubicLifts

variable {R K : Type} [CommRing R] [Field K]

def cubic (c P : R × R) : R := P.1 ^ 3 + c.1 * P.1 + c.2 - P.2 ^ 2

def phase (d P : R × R) : R := d.1 * P.1 + d.2 * P.2

def jet (c d P : R × R) : R := d.2 * (3 * P.1 ^ 2 + c.1) + 2 * d.1 * P.2

def bend (d P : R × R) : R := 3 * d.2 ^ 2 * P.1 - d.1 ^ 2

def slide (d P : R × R) (z : R) : R × R := (P.1 + d.2*z, P.2 - d.1*z)

def smooth (c : R × R) : Prop := 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ≠ 0

def primitive (d : R × R) : Prop := IsUnit d.1 ∨ IsUnit d.2

def contact (c d P : R × R) : Prop := cubic c P = 0 ∧ jet c d P = 0

def ordinary (c d P : R × R) : Prop := contact c d P ∧ bend d P ≠ 0

def twoMarks (c d : R × R) : Prop :=
  ∃ P Q, contact c d P ∧ contact c d Q ∧ P.1 ≠ Q.1

def pairMap (ρ : R →+* K) (P : R × R) : K × K := (ρ P.1, ρ P.2)

@[simp] theorem pair_fst (ρ : R →+* K) (P : R × R) : (pairMap ρ P).1 = ρ P.1 := rfl
@[simp] theorem pair_snd (ρ : R →+* K) (P : R × R) : (pairMap ρ P).2 = ρ P.2 := rfl

@[simp] theorem map_cubic (ρ : R →+* K) (c P : R × R) :
    ρ (cubic c P) = cubic (pairMap ρ c) (pairMap ρ P) := by simp [cubic]

@[simp] theorem map_phase (ρ : R →+* K) (d P : R × R) :
    ρ (phase d P) = phase (pairMap ρ d) (pairMap ρ P) := by simp [phase]

@[simp] theorem map_jet (ρ : R →+* K) (c d P : R × R) :
    ρ (jet c d P) = jet (pairMap ρ c) (pairMap ρ d) (pairMap ρ P) := by simp [jet, map_ofNat]

@[simp] theorem map_bend (ρ : R →+* K) (d P : R × R) :
    ρ (bend d P) = bend (pairMap ρ d) (pairMap ρ P) := by simp [bend, map_ofNat]

@[simp] theorem slide_zero (d P : R × R) : slide d P 0 = P := by simp [slide]

@[simp] theorem slide_back (d P : R × R) (z : R) :
    slide d (slide d P z) (-z) = P := by ext <;> simp [slide]

@[simp] theorem phase_slide (d P : R × R) (z : R) :
    phase d (slide d P z) = phase d P := by unfold phase slide; dsimp; ring

theorem jet_slide (c d P : R × R) (z : R) :
    jet c d (slide d P z) = jet c d P + z*(2*bend d P + 3*d.2^3*z) := by
  simp only [jet, bend, slide]; ring

theorem cubic_slide (c d P : R × R) (z : R) :
    cubic c (slide d P z) =
    cubic c P + z * (jet c d P + z * (bend d P + d.2^3*z)) := by
  simp only [cubic, jet, bend, slide]; ring

theorem map_slide_zero {ρ : R →+* K} (d P : R × R) {z : R} (h : ρ z = 0) :
    pairMap ρ (slide d P z) = pairMap ρ P := by simp [slide, pairMap, h]

theorem phase_param {d P Q : R × R} (hd : primitive d) (hp : phase d P = phase d Q) :
    ∃ z, slide d P z = Q := by
  unfold phase at hp
  rcases hd with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨↑u⁻¹ * (P.2-Q.2), ?_⟩
    ext
    · apply (show IsUnit d.1 from ⟨u,hu⟩).mul_left_cancel
      simp only [slide]
      rw [← hu] at hp ⊢
      linear_combination hp + d.2 * (P.2-Q.2) * (u.mul_inv)
    · simp only [slide, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
      ring
  · refine ⟨↑u⁻¹ * (Q.1-P.1), ?_⟩
    ext
    · simp only [slide, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
      ring
    · apply (show IsUnit d.2 from ⟨u,hu⟩).mul_left_cancel
      simp only [slide]
      rw [← hu] at hp ⊢
      linear_combination hp - d.1 * (Q.1-P.1) * (u.mul_inv)

theorem slide_inj {d : R × R} (hd : primitive d) (P : R × R) :
    Function.Injective (slide d P) := by
  intro x y h
  simp only [slide, Prod.mk.injEq] at h
  rcases hd with h' | h'
  · exact h'.mul_left_cancel (sub_right_inj.mp h.2)
  · exact h'.mul_left_cancel (add_left_cancel h.1)

theorem no_singularity {c P : K × K} (hs : smooth c) (hp : cubic c P = 0)
    (hy : P.2 = 0) : 3 * P.1 ^ 2 + c.1 ≠ 0 := by
  intro hx
  unfold cubic at hp
  have ha : c.1 = -(3 * P.1 ^ 2) := by linear_combination hx
  have hb : c.2 = 2 * P.1 ^ 3 := by rw [hy,ha] at hp; linear_combination hp
  apply hs
  rw [ha,hb]
  ring

theorem unique_contact {c d P Q : K × K} (hd : primitive d)
    (hP : ordinary c d P) (hQ : contact c d Q) (he : phase d P = phase d Q) : P = Q := by
  obtain ⟨z, rfl⟩ := phase_param hd he
  by_cases hz : z = 0
  · simp [hz]
  have hf := hQ.1
  have hg := hQ.2
  rw [cubic_slide, hP.1.1, hP.1.2, zero_add, zero_add] at hf
  rw [jet_slide, hP.1.2, zero_add] at hg
  have hf' := (mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hz)).resolve_left hz
  have hg' := (mul_eq_zero.mp hg).resolve_left hz
  exfalso
  apply hP.2
  linear_combination 3 * hf' - hg'

end CubicLifts
