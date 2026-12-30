import Splitting.Six

namespace Splitting.Actions

def ForkWorld (a : Int) (b : Nat) (A : SixMatrix) : Prop :=
  (3 : Int)^b ∣ A.x - A.w ∧ (3 : Int)^b ∣ A.y + 3*a*A.z

def forkDet (A : SixMatrix) : Int := A.x*A.w - A.y*A.z

def forkAdj (A : SixMatrix) : SixMatrix := ⟨A.w, -A.y, -A.z, A.x⟩

def forkConj (P A : SixMatrix) : SixMatrix := sixMul (sixMul P A) (forkAdj P)

def forkShear (t : Int) : SixMatrix := ⟨1, t, 0, 1⟩
def forkDiag (r s : Int) : SixMatrix := ⟨r, 0, 0, s⟩

/-- An integral determinant-one matrix for all r and s, even if r*s ≠ 1. -/
def forkLift (r s : Int) : SixMatrix := ⟨r*(2-r*s), r*s-1, 1-r*s, s⟩

def ForkSquare (n : Int) (A : SixMatrix) : Prop :=
  sixMul A A = ⟨-n, 0, 0, -n⟩

def ForkHas (a : Int) (b : Nat) (n : Int) : Prop :=
  ∃ A, ForkWorld a b A ∧ ForkSquare n A

theorem fork_inverse (P : SixMatrix) (hp : forkDet P = 1) :
    sixMul P (forkAdj P) = sixId ∧ sixMul (forkAdj P) P = sixId := by
  simp only [forkDet, sixMul, forkAdj, sixId, SixMatrix.mk.injEq] at *
  grind

theorem fork_det_mul (P Q : SixMatrix) :
    forkDet (sixMul P Q) = forkDet P * forkDet Q := by
  simp only [forkDet, sixMul]
  grind

theorem fork_conj_product (P Q A : SixMatrix) :
    forkConj (sixMul P Q) A = forkConj P (forkConj Q A) := by
  simp only [forkConj, forkAdj, sixMul, SixMatrix.mk.injEq]
  grind

theorem fork_lift_det (r s : Int) : forkDet (forkLift r s) = 1 := by
  simp only [forkDet, forkLift]
  grind

theorem fork_lift_mod (r s : Int) (h : 27 ∣ r*s-1) :
    SixCongruent 27 (forkLift r s) (forkDiag r s) := by
  obtain ⟨u, hu⟩ := h
  simp only [SixCongruent, forkLift, forkDiag]
  exact ⟨⟨-r*u, by grind⟩, ⟨u, by grind⟩, ⟨-u, by grind⟩, ⟨0, by grind⟩⟩

theorem fork_congr_right {p : Int} {A B : SixMatrix} (h : SixCongruent p A B)
    (C : SixMatrix) : SixCongruent p (sixMul A C) (sixMul B C) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, ⟨t, ht⟩⟩ := h
  simp only [SixCongruent, sixMul]
  exact ⟨⟨u*C.x + v*C.z, by grind⟩, ⟨u*C.y + v*C.w, by grind⟩,
    ⟨w*C.x + t*C.z, by grind⟩, ⟨w*C.y + t*C.w, by grind⟩⟩

theorem fork_congr_left {p : Int} {A B : SixMatrix} (h : SixCongruent p A B)
    (C : SixMatrix) : SixCongruent p (sixMul C A) (sixMul C B) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, ⟨t, ht⟩⟩ := h
  simp only [SixCongruent, sixMul]
  exact ⟨⟨C.x*u + C.y*w, by grind⟩, ⟨C.x*v + C.y*t, by grind⟩,
    ⟨C.z*u + C.w*w, by grind⟩, ⟨C.z*v + C.w*t, by grind⟩⟩

theorem fork_congr_adj {p : Int} {A B : SixMatrix} (h : SixCongruent p A B) :
    SixCongruent p (forkAdj A) (forkAdj B) := by
  obtain ⟨u, ⟨v, hv⟩, ⟨w, hw⟩, t⟩ := h
  exact ⟨t, ⟨-v, by simp only [forkAdj]; grind⟩, ⟨-w, by simp only [forkAdj]; grind⟩, u⟩

theorem fork_lift_world (A : SixMatrix) (r s : Int) (h : 27 ∣ r*s-1)
    (hd : ForkWorld 1 3 (forkConj (forkDiag r s) A)) :
    ForkWorld 1 3 (forkConj (forkLift r s) A) := by
  have c := fork_lift_mod r s h
  have e := fork_congr_right (fork_congr_right c A) (forkAdj (forkLift r s))
  have f := fork_congr_left (fork_congr_adj c) (sixMul (forkDiag r s) A)
  simp only [SixCongruent] at e f
  simp only [ForkWorld, forkConj, show (3 : Int)^3 = 27 by decide] at hd ⊢
  omega

/-- Ambient operations used with a single transported action. -/
def forkScalar (n : Int) : SixMatrix := ⟨n, 0, 0, n⟩

def forkLinear (u v : Int) (A B : SixMatrix) : SixMatrix :=
  ⟨u*A.x + v*B.x, u*A.y + v*B.y, u*A.z + v*B.z, u*A.w + v*B.w⟩

theorem fork_conj_linear (P : SixMatrix) (u v : Int) (A B : SixMatrix) :
    forkConj P (forkLinear u v A B) = forkLinear u v (forkConj P A) (forkConj P B) := by
  simp only [forkConj, forkLinear, sixMul, SixMatrix.mk.injEq]
  grind

theorem fork_conj_scalar (P : SixMatrix) (hp : forkDet P = 1) (n : Int) :
    forkConj P (forkScalar n) = forkScalar n := by
  simp only [forkConj, forkScalar, forkAdj, sixMul, SixMatrix.mk.injEq, forkDet] at *
  grind

theorem fork_mul_assoc (A B C : SixMatrix) :
    sixMul (sixMul A B) C = sixMul A (sixMul B C) := by
  simp only [sixMul, SixMatrix.mk.injEq]
  grind

theorem fork_conj_mul (P : SixMatrix) (hp : forkDet P = 1) (A B : SixMatrix) :
    forkConj P (sixMul A B) = sixMul (forkConj P A) (forkConj P B) := by
  have hi := (fork_inverse P hp).2
  simp only [forkConj, fork_mul_assoc]
  rw [← fork_mul_assoc (forkAdj P) P _, hi]
  simp [sixMul, sixId]

theorem fork_conj_injective (P : SixMatrix) (hp : forkDet P = 1) (A B : SixMatrix) :
    forkConj P A = forkConj P B ↔ A = B := by
  constructor
  · intro e
    have h := congrArg (forkConj (forkAdj P)) e
    rw [← fork_conj_product, ← fork_conj_product, (fork_inverse P hp).2] at h
    cases A
    cases B
    simpa [forkConj, sixId, forkAdj, sixMul] using h
  · rintro rfl
    rfl

theorem fork_square_transport (P : SixMatrix) (hp : forkDet P = 1) (n : Int)
    (A : SixMatrix) : ForkSquare n (forkConj P A) ↔ ForkSquare n A := by
  have h := fork_conj_injective P hp (sixMul A A) (forkScalar (-n))
  rw [fork_conj_mul P hp A A, fork_conj_scalar P hp] at h
  exact h

theorem fork_unit_square (z : Int) (hz : ¬ 3 ∣ z) : 3 ∣ 1 - z*z := by
  have hr : z%3 = 1 ∨ z%3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod]
  rcases hr with h | h <;> rw [h] <;> decide

/-- A shear by a multiple of nine makes the diagonal gap vanish modulo 27
    while leaving the lower-left entry fixed and preserving the second test. -/
theorem fork_shear_stage (A : SixMatrix) (ha : ForkWorld 1 2 A) (hz : ¬ 3 ∣ A.z) :
    ∃ t : Int, let B := forkConj (forkShear t) A
      27 ∣ B.x - B.w ∧ 9 ∣ B.y + 3*B.z ∧ ¬ 3 ∣ B.z := by
  simp only [ForkWorld, show (3 : Int)^2 = 9 by decide, Int.mul_one] at ha
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := ha
  obtain ⟨k, hk⟩ := fork_unit_square A.z hz
  let q := a*A.z
  refine ⟨9*q, ?_⟩
  simp only [forkConj, forkShear, sixMul, forkAdj, Int.mul_one, Int.one_mul,
    Int.zero_mul, Int.mul_zero, Int.neg_zero, Int.add_zero, Int.zero_add]
  refine ⟨⟨a*(1-2*k), ?_⟩, ⟨c - 9*(q*a + q*q*A.z), ?_⟩, hz⟩
  · unfold q
    grind
  · grind

/-- The second test can be corrected by diagonal conjugation modulo 27.
    The formula r = 1 + 3v, s = 1 - 3v + 9v² has rs = 1 + 27v³. -/
theorem fork_diagonal_stage (A : SixMatrix) (hgap : 27 ∣ A.x - A.w)
    (hdir : 9 ∣ A.y + 3*A.z) (hz : ¬ 3 ∣ A.z) :
    ∃ r s : Int, 27 ∣ r*s - 1 ∧ ForkWorld 1 3 (forkConj (forkDiag r s) A) := by
  obtain ⟨a, ha⟩ := hgap
  obtain ⟨c, hc⟩ := hdir
  obtain ⟨k, hk⟩ := fork_unit_square A.z hz
  let v := c*A.z
  let r := 1+3*v
  let s := 1-3*v+9*v*v
  refine ⟨r, s, ⟨v*v*v, ?_⟩, ?_⟩
  · unfold r s
    grind
  · simp only [ForkWorld, show (3 : Int)^3 = 27 by decide, forkConj, forkDiag, sixMul,
      forkAdj, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.neg_zero, Int.add_zero, Int.zero_add]
    refine ⟨⟨r*s*a, by grind⟩, ?_⟩
    have hmod : c - v*A.z = 3*(c*k) := by
      unfold v
      grind
    refine ⟨c*k + 2*v*c + 3*v*v*c - v*A.z + 2*v*v*A.z -
      6*v*v*v*A.z + 9*v*v*v*v*A.z, ?_⟩
    unfold r s
    grind

theorem fork_unit_conjugate (A : SixMatrix) (ha : ForkWorld 1 2 A) (hz : ¬ 3 ∣ A.z) :
    ∃ P : SixMatrix, forkDet P = 1 ∧ ForkWorld 1 3 (forkConj P A) := by
  obtain ⟨t, hg, hd, hu⟩ := fork_shear_stage A ha hz
  obtain ⟨r, s, h, hdiag⟩ := fork_diagonal_stage _ hg hd hu
  refine ⟨sixMul (forkLift r s) (forkShear t), ?_, ?_⟩
  · rw [fork_det_mul, fork_lift_det]
    simp [forkShear, forkDet]
  · rw [fork_conj_product]
    exact fork_lift_world _ r s h hdiag

theorem fork_multiple_branch (A : SixMatrix) (ha : ForkWorld 1 2 A) :
    ForkWorld 2 2 A ↔ 3 ∣ A.z := by
  simp only [ForkWorld, show (3 : Int)^2 = 9 by decide] at ha ⊢
  omega

/-- The quantifier on P is inside the quantifier on the source action. -/
theorem fork_single_coverage (A : SixMatrix) (ha : ForkWorld 1 2 A) :
    ForkWorld 2 2 A ∨
    ∃ P Q : SixMatrix, forkDet P = 1 ∧ sixMul P Q = sixId ∧ sixMul Q P = sixId ∧
      ForkWorld 1 3 (sixMul (sixMul P A) Q) := by
  by_cases h : 3 ∣ A.z
  · exact Or.inl ((fork_multiple_branch A ha).mpr h)
  · obtain ⟨P, hp, hc⟩ := fork_unit_conjugate A ha h
    obtain ⟨hl, hr⟩ := fork_inverse P hp
    exact Or.inr ⟨P, forkAdj P, hp, hl, hr, hc⟩

theorem fork_square_on_pairs (n : Int) (A : SixMatrix) :
    ForkSquare n A ↔ ∀ v : Int × Int, sixAct A (sixAct A v) = (-n*v.1, -n*v.2) := by
  unfold ForkSquare
  rw [← six_action_faithful]
  simp only [six_action_product]
  apply forall_congr'
  intro v
  simp [sixAct]

theorem fork_square_trace (n : Int) (hn : 0 < n) (A : SixMatrix) (h : ForkSquare n A) :
    A.w = -A.x ∧ A.x*A.x + A.y*A.z = -n := by
  simp only [ForkSquare, sixMul, SixMatrix.mk.injEq] at h
  obtain ⟨hd, _, hl, _⟩ := h
  have nz : A.z ≠ 0 := by
    intro hzero
    rw [hzero, Int.mul_zero, Int.add_zero] at hd
    have nonnegative : 0 ≤ A.x*A.x := by
      rcases Int.le_total 0 A.x with hpos | hneg
      · exact Int.mul_nonneg hpos hpos
      · exact Int.mul_nonneg_of_nonpos_of_nonpos hneg hneg
    omega
  have prod : A.z*(A.x + A.w) = 0 := by grind
  have trace := (Int.mul_eq_zero.mp prod).resolve_left nz
  exact ⟨by omega, hd⟩

theorem fork_divisible_square (z : Int) (h : 3 ∣ z*z) : 3 ∣ z := by
  by_cases hz : 3 ∣ z
  · exact hz
  · have hunit := fork_unit_square z hz
    omega

/-- At depth three, the required valuation of the square would first
    force z divisible by three, then by nine, making it too large. -/
theorem fork_no_eighty_one : ¬ ForkHas 1 3 81 := by
  rintro ⟨A, ha, hs⟩
  obtain ⟨ht, hd⟩ := fork_square_trace 81 (by decide) A hs
  simp only [ForkWorld, show (3 : Int)^3 = 27 by decide, Int.mul_one] at ha
  obtain ⟨hgap, ⟨v, hv⟩⟩ := ha
  have hx : 27 ∣ A.x := by omega
  obtain ⟨u, hu⟩ := hx
  have hy : A.y = 27*v - 3*A.z := by omega
  rw [hu, hy] at hd
  have e : 729*(u*u) + 27*(v*A.z) - 3*(A.z*A.z) = -81 := by grind
  obtain ⟨t, ht⟩ := fork_divisible_square A.z (by omega)
  rw [ht] at e
  have f : 729*(u*u) + 81*(v*t) - 27*(t*t) = -81 := by grind
  obtain ⟨r, hr⟩ := fork_divisible_square t (by omega)
  rw [hr] at f
  have g : 729*(u*u) + 243*(v*r) - 243*(r*r) = -81 := by grind
  omega

/-- The first rival in the comparison would require 2z² = 1 modulo three. -/
theorem fork_no_three : ¬ ForkHas 2 2 3 := by
  rintro ⟨A, ha, hs⟩
  obtain ⟨ht, hd⟩ := fork_square_trace 3 (by decide) A hs
  simp only [ForkWorld, show (3 : Int)^2 = 9 by decide] at ha
  obtain ⟨hgap, ⟨v, hv⟩⟩ := ha
  have hx : 9 ∣ A.x := by omega
  obtain ⟨u, hu⟩ := hx
  have hy : A.y = 9*v - 6*A.z := by omega
  rw [hu, hy] at hd
  have e : 81*(u*u) + 9*(v*A.z) - 6*(A.z*A.z) = -3 := by grind
  by_cases h : 3 ∣ A.z
  · have hzero : 3 ∣ A.z*A.z := Int.dvd_mul_of_dvd_left h
    omega
  · have hunit := fork_unit_square A.z h
    omega

def forkThree : SixMatrix := ⟨0, -3, 1, 0⟩
def forkEightyOne : SixMatrix := ⟨0, -9, 9, 0⟩

theorem fork_witness_three :
    ForkSquare 3 forkThree ∧ ForkWorld 1 2 forkThree ∧ ForkWorld 1 3 forkThree := by
  exact ⟨rfl, by unfold ForkWorld; decide, by unfold ForkWorld; decide⟩

theorem fork_witness_eighty_one :
    ForkSquare 81 forkEightyOne ∧ ForkWorld 1 2 forkEightyOne ∧ ForkWorld 2 2 forkEightyOne := by
  exact ⟨rfl, by unfold ForkWorld; decide, by unfold ForkWorld; decide⟩

theorem fork_two_laws :
    (ForkHas 1 2 3 ∧ ForkHas 1 2 81) ∧
    (ForkHas 1 3 3 ∧ ¬ ForkHas 1 3 81) ∧
    (¬ ForkHas 2 2 3 ∧ ForkHas 2 2 81) := by
  obtain ⟨h3, a3, b3⟩ := fork_witness_three
  obtain ⟨h81, a81, b81⟩ := fork_witness_eighty_one
  exact ⟨⟨⟨_, a3, h3⟩, ⟨_, a81, h81⟩⟩, ⟨⟨_, b3, h3⟩, fork_no_eighty_one⟩,
    ⟨fork_no_three, ⟨_, b81, h81⟩⟩⟩

end Splitting.Actions
