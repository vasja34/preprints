import Std

namespace Splitting.Actions

structure SixMatrix where
  x : Int
  y : Int
  z : Int
  w : Int

def sixAct (A : SixMatrix) (v : Int × Int) : Int × Int :=
  (A.x * v.1 + A.y * v.2, A.z * v.1 + A.w * v.2)

def sixMul (A B : SixMatrix) : SixMatrix :=
  ⟨A.x * B.x + A.y * B.z, A.x * B.y + A.y * B.w,
   A.z * B.x + A.w * B.z, A.z * B.y + A.w * B.w⟩

def sixZero : SixMatrix := ⟨0, 0, 0, 0⟩
def sixId : SixMatrix := ⟨1, 0, 0, 1⟩
def sixN : SixMatrix := ⟨0, -1, 1, 3⟩
def sixJ : SixMatrix := ⟨0, -1, 1, 0⟩
def sixC : SixMatrix := ⟨0, -1, 1, -1⟩

def SixCongruent (s : Int) (A B : SixMatrix) : Prop :=
  s ∣ A.x - B.x ∧ s ∣ A.y - B.y ∧ s ∣ A.z - B.z ∧ s ∣ A.w - B.w

def SixAllowed (s : Int) (A : SixMatrix) : Prop :=
  SixCongruent s (sixMul A sixN) (sixMul sixN A)

/-- Integer span of I, N, s E₁₁ and s E₁₂. -/
def SixSpan (s : Int) (A : SixMatrix) : Prop :=
  ∃ i n r t : Int, A = ⟨i + s*r, -n + s*t, n, i + 3*n⟩

/-- A² + k A + I, evaluated on the full matrix. -/
def sixPoly (k : Int) (A : SixMatrix) : SixMatrix :=
  let B := sixMul A A
  ⟨B.x + k*A.x + 1, B.y + k*A.y, B.z + k*A.z, B.w + k*A.w + 1⟩

def SixQuarter (A : SixMatrix) : Prop :=
  ∀ v : Int × Int, sixAct A (sixAct A v) = (-v.1, -v.2)

def SixPhiThree (A : SixMatrix) : Prop :=
  ∀ v : Int × Int,
    let u := sixAct A v
    let t := sixAct A u
    (t.1 + u.1 + v.1, t.2 + u.2 + v.2) = ((0, 0) : Int × Int)

def SixCase (s : Int) : Prop := s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 6

def SixQ (s : Int) : Prop := ∃ A, SixAllowed s A ∧ SixQuarter A
def SixU (s : Int) : Prop := ∃ A, SixAllowed s A ∧ SixPhiThree A

theorem six_action_product (A B : SixMatrix) (v : Int × Int) :
    sixAct (sixMul A B) v = sixAct A (sixAct B v) := by
  apply Prod.ext <;> simp only [sixMul, sixAct] <;> grind

theorem six_action_faithful (A B : SixMatrix) :
    (∀ v, sixAct A v = sixAct B v) ↔ A = B := by
  constructor
  · intro h
    have h₁ := h (1, 0)
    have h₂ := h (0, 1)
    simp [sixAct] at h₁ h₂
    cases A
    cases B
    simp_all
  · rintro rfl v
    rfl

theorem six_congruent_down {p s : Int} {A B : SixMatrix} (d : p ∣ s)
    (h : SixCongruent s A B) : SixCongruent p A B :=
  ⟨Int.dvd_trans d h.1, Int.dvd_trans d h.2.1,
    Int.dvd_trans d h.2.2.1, Int.dvd_trans d h.2.2.2⟩

theorem six_allowed_iff (s : Int) (A : SixMatrix) :
    SixAllowed s A ↔ s ∣ A.y + A.z ∧ s ∣ A.w - A.x - 3*A.z := by
  simp only [SixAllowed, SixCongruent, sixMul, sixN]
  constructor
  · rintro ⟨⟨a, ha⟩, _, ⟨b, hb⟩, _⟩
    exact ⟨⟨a, by grind⟩, ⟨b, by grind⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, by grind⟩, ⟨b + 3*a, by grind⟩, ⟨b, by grind⟩, ⟨-a, by grind⟩⟩

theorem six_span_iff (s : Int) (A : SixMatrix) : SixAllowed s A ↔ SixSpan s A := by
  rw [six_allowed_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨A.w - 3*A.z, A.z, -b, a, ?_⟩
    cases A
    simp only [SixMatrix.mk.injEq] at *
    grind
  · rintro ⟨i, n, r, t, rfl⟩
    exact ⟨⟨t, by grind⟩, ⟨-r, by grind⟩⟩

/-- Congruence of matrices can also be tested on the two outputs at every input. -/
theorem six_congruent_actions (s : Int) (A B : SixMatrix) :
    SixCongruent s A B ↔ ∀ v : Int × Int,
      s ∣ (sixAct A v).1 - (sixAct B v).1 ∧ s ∣ (sixAct A v).2 - (sixAct B v).2 := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ v
    simp only [sixAct]
    exact ⟨⟨a*v.1 + b*v.2, by grind⟩, ⟨c*v.1 + d*v.2, by grind⟩⟩
  · intro h
    have h₁ := h (1, 0)
    have h₂ := h (0, 1)
    simp [sixAct] at h₁ h₂
    exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

theorem six_allowed_on_pairs (s : Int) (A : SixMatrix) :
    SixAllowed s A ↔ ∀ v : Int × Int,
      s ∣ (sixAct A (sixAct sixN v)).1 - (sixAct sixN (sixAct A v)).1 ∧
      s ∣ (sixAct A (sixAct sixN v)).2 - (sixAct sixN (sixAct A v)).2 := by
  simp only [SixAllowed, six_congruent_actions, six_action_product]

theorem six_case_iff (s : Int) : SixCase s ↔ 0 < s ∧ s ∣ 6 := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> decide
  · rintro ⟨pos, div⟩
    have bound := Int.le_of_dvd (by decide : (0 : Int) < 6) div
    have h₄ : s ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ (4 : Int) ∣ 6) div
    have h₅ : s ≠ 5 := by
      rintro rfl
      exact (by decide : ¬ (5 : Int) ∣ 6) div
    unfold SixCase
    omega

theorem six_prime_tests (s : Int) (hs : SixCase s) (A : SixMatrix) :
    SixAllowed s A ↔ (2 ∣ s → SixAllowed 2 A) ∧ (3 ∣ s → SixAllowed 3 A) := by
  simp only [six_allowed_iff]
  rcases hs with rfl | rfl | rfl | rfl <;> omega

/-- The four depth matrices from the fixed table, before reduction.
    This predicate records supplied values. It makes no graph assertion. -/
def SixDepthRow (s : Int) (D : SixMatrix) : Prop :=
  (s = 1 ∧ D = ⟨21, 6, -6, 33⟩) ∨ (s = 2 ∧ D = ⟨6, -9, -15, 21⟩) ∨
  (s = 3 ∧ D = ⟨13, 16, -16, 37⟩) ∨ (s = 6 ∧ D = ⟨58, 85, 17, 109⟩)

theorem six_depth_cases (s : Int) : (∃ D, SixDepthRow s D) ↔ SixCase s := by
  constructor
  · rintro ⟨D, h⟩
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [SixCase]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

theorem six_depth_commutant (s : Int) (D : SixMatrix) (h : SixDepthRow s D) (A : SixMatrix) :
    SixCongruent 6 (sixMul A D) (sixMul D A) ↔ SixAllowed s A := by
  rw [six_allowed_iff]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [SixCongruent, sixMul] <;> omega

theorem six_poly_action (k : Int) (A : SixMatrix) (v : Int × Int) :
    sixAct (sixPoly k A) v =
      ((sixAct A (sixAct A v)).1 + k*(sixAct A v).1 + v.1,
       (sixAct A (sixAct A v)).2 + k*(sixAct A v).2 + v.2) := by
  rw [← six_action_product]
  apply Prod.ext <;> simp only [sixPoly, sixAct] <;> grind

theorem six_quarter_iff (A : SixMatrix) : SixQuarter A ↔ sixPoly 0 A = sixZero := by
  rw [← six_action_faithful]
  unfold SixQuarter
  apply forall_congr'
  intro v
  rw [six_poly_action]
  simp only [sixZero, sixAct, Prod.mk.injEq]
  omega

theorem six_phi_three_iff (A : SixMatrix) : SixPhiThree A ↔ sixPoly 1 A = sixZero := by
  rw [← six_action_faithful]
  unfold SixPhiThree
  apply forall_congr'
  intro v
  rw [six_poly_action]
  simp [sixZero, sixAct]

theorem six_reduce_polynomial (p x y z w k u t : Int)
    (h : p ∣ x*y + z*w + k*u + t) :
    p ∣ x%p * (y%p) + z%p * (w%p) + k * (u%p) + t := by
  have mul (a b : Int) : p ∣ a*b - a%p * (b%p) :=
    Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.mul_emod a b p))
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := mul x y
  obtain ⟨c, hc⟩ := mul z w
  have hu := Int.emod_add_mul_ediv u p
  exact ⟨a - b - c - k*(u/p), by grind⟩

theorem six_first_column (p k : Int) (A : SixMatrix)
    (h : SixCongruent p (sixPoly k A) sixZero) :
    p ∣ A.x%p * (A.x%p) + A.y%p * (A.z%p) + k*(A.x%p) + 1 ∧
    p ∣ A.z%p * (A.x%p) + A.w%p * (A.z%p) + k*(A.z%p) + 0 := by
  have a := h.1
  have b := h.2.2.1
  simp only [sixPoly, sixMul, sixZero, Int.sub_zero] at a b
  exact ⟨six_reduce_polynomial _ _ _ _ _ _ _ _ a,
    six_reduce_polynomial _ _ _ _ _ _ _ _ (by simpa only [Int.add_zero] using b)⟩

/-- In the constrained image at two every modular quarter turn is scalar. -/
theorem six_quarter_mod_two (A : SixMatrix) (ha : SixAllowed 2 A)
    (h : SixCongruent 2 (sixPoly 0 A) sixZero) : SixCongruent 2 A sixId := by
  obtain ⟨f, g⟩ := six_first_column 2 0 A h
  obtain ⟨a, b⟩ := (six_allowed_iff 2 A).mp ha
  have hy : A.y%2 = A.z%2 := by omega
  have hw : A.w%2 = (A.x%2 + A.z%2)%2 := by omega
  rw [hy] at f
  rw [hw] at g
  have hx : A.x%2 = 0 ∨ A.x%2 = 1 := by omega
  have hz : A.z%2 = 0 ∨ A.z%2 = 1 := by omega
  simp only [SixCongruent, sixId]
  rcases hx with hx | hx <;> rcases hz with hz | hz <;>
    simp [hx, hz] at f g <;> omega

/-- In the constrained image at three every root of X² + X + I is scalar. -/
theorem six_phi_three_mod_three (A : SixMatrix) (ha : SixAllowed 3 A)
    (h : SixCongruent 3 (sixPoly 1 A) sixZero) : SixCongruent 3 A sixId := by
  obtain ⟨f, g⟩ := six_first_column 3 1 A h
  obtain ⟨a, b⟩ := (six_allowed_iff 3 A).mp ha
  have hy : A.y%3 = (-(A.z%3))%3 := by omega
  have hw : A.w%3 = A.x%3 := by omega
  rw [hy] at f
  rw [hw] at g
  have hx : A.x%3 = 0 ∨ A.x%3 = 1 ∨ A.x%3 = 2 := by omega
  have hz : A.z%3 = 0 ∨ A.z%3 = 1 ∨ A.z%3 = 2 := by omega
  simp only [SixCongruent, sixId]
  rcases hx with hx | hx | hx <;> rcases hz with hz | hz | hz <;>
    simp [hx, hz] at f g <;> omega

/-- For A = I + pY, the upper-left entry of A² + (p−2)A + I
    is p modulo p². Only the entries of the congruence are assumed. -/
theorem six_scalar_obstruction (p : Int) (hp : p = 2 ∨ p = 3)
    (A : SixMatrix) (h : SixCongruent p A sixId) :
    ¬ SixCongruent (p*p) (sixPoly (p-2) A) sixZero := by
  simp only [SixCongruent, sixId, Int.sub_zero] at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, _⟩ := h
  have hx : A.x = 1 + p*a := by omega
  have e : A.x*A.x + A.y*A.z + (p-2)*A.x + 1 = p + p*p*(a + a*a + b*c) := by
    rw [hx, hb, hc]
    grind
  intro lifted
  have diagonal := lifted.1
  simp only [sixPoly, sixMul, sixZero, Int.sub_zero] at diagonal
  rw [e] at diagonal
  rcases hp with rfl | rfl <;> omega

theorem six_no_quarter_mod_four (A : SixMatrix) (ha : SixAllowed 2 A) :
    ¬ SixCongruent 4 (sixPoly 0 A) sixZero := by
  intro h
  have base := six_quarter_mod_two A ha (six_congruent_down (by decide : (2 : Int) ∣ 4) h)
  exact six_scalar_obstruction 2 (Or.inl rfl) A base h

theorem six_no_phi_three_mod_nine (A : SixMatrix) (ha : SixAllowed 3 A) :
    ¬ SixCongruent 9 (sixPoly 1 A) sixZero := by
  intro h
  have base := six_phi_three_mod_three A ha (six_congruent_down (by decide : (3 : Int) ∣ 9) h)
  exact six_scalar_obstruction 3 (Or.inr rfl) A base h

theorem six_congruent_of_eq (s : Int) {A B : SixMatrix} (e : A = B) :
    SixCongruent s A B := by
  rw [e]
  simp [SixCongruent]

theorem six_quarter_witness : SixQuarter sixJ :=
  (six_quarter_iff sixJ).mpr rfl

theorem six_phi_three_witness : SixPhiThree sixC :=
  (six_phi_three_iff sixC).mpr rfl

theorem six_quarter_criterion (s : Int) (hs : SixCase s) :
    SixQ s ↔ ¬ (2 : Int) ∣ s := by
  constructor
  · rintro ⟨A, ha, hq⟩ d
    exact six_no_quarter_mod_four A (six_congruent_down d ha)
      (six_congruent_of_eq 4 ((six_quarter_iff A).mp hq))
  · intro good
    refine ⟨sixJ, ?_, six_quarter_witness⟩
    rw [six_allowed_iff]
    rcases hs with rfl | rfl | rfl | rfl <;> first | decide | omega

theorem six_phi_three_criterion (s : Int) (hs : SixCase s) :
    SixU s ↔ ¬ (3 : Int) ∣ s := by
  constructor
  · rintro ⟨A, ha, hu⟩ d
    exact six_no_phi_three_mod_nine A (six_congruent_down d ha)
      (six_congruent_of_eq 9 ((six_phi_three_iff A).mp hu))
  · intro good
    refine ⟨sixC, ?_, six_phi_three_witness⟩
    rw [six_allowed_iff]
    rcases hs with rfl | rfl | rfl | rfl <;> first | decide | omega

theorem six_four_answers :
    (SixQ 1 ∧ SixU 1) ∧ (¬ SixQ 2 ∧ SixU 2) ∧
    (SixQ 3 ∧ ¬ SixU 3) ∧ (¬ SixQ 6 ∧ ¬ SixU 6) := by
  have h₁ : SixCase 1 := Or.inl rfl
  have h₂ : SixCase 2 := Or.inr (Or.inl rfl)
  have h₃ : SixCase 3 := Or.inr (Or.inr (Or.inl rfl))
  have h₆ : SixCase 6 := Or.inr (Or.inr (Or.inr rfl))
  rw [six_quarter_criterion _ h₁, six_phi_three_criterion _ h₁,
      six_quarter_criterion _ h₂, six_phi_three_criterion _ h₂,
      six_quarter_criterion _ h₃, six_phi_three_criterion _ h₃,
      six_quarter_criterion _ h₆, six_phi_three_criterion _ h₆]
  decide

end Splitting.Actions
