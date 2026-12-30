import Splitting.Device

namespace Splitting.Panels
open Splitting Splitting.Term Splitting.Marks

def panel := layout c a (a ◇ a)

def partner (u p : Term) : Term := (u ◇ u) ◇ mirror p

def square (F : Pattern) (p : Term) : Bool :=
  let r := partner (a ◇ a) p
  let s := partner a r
  let t := partner c s
  xor (F .third (gap p (a ◇ a)))
    (xor (F .second (gap r a)) (xor (F .first (gap s c)) (F .second (gap t a))))

def Squares (F : Pattern) : Prop := ∀ p, square F p = false

def WellFormed (F : Pattern) : Prop := ∀ i, ValidRow (F i)

def fromReader (q : Reader) : Pattern := fun i x => bit q (panel i) x

variable {u v w x y z : Term} {q : Reader} {F : Pattern}

theorem partner_input (u p : Term) : mirror (gap p u) ◇ u ≃ₛ partner u p := by
  rw [gap, mirror, reverse_twice]
  exact (Eqv.assoc _ _ _).trans (.swap _ _)

theorem partner_involution (u p : Term) : partner u (partner u p) ≃ₛ p := by
  change (u ◇ u) ◇ mirror ((u ◇ u) ◇ mirror p) ≃ₛ p
  rw [mirror, reverse_twice]
  exact (Eqv.assoc _ _ _).symm.trans
    ((Eqv.pair (opposite _) (.refl _)).trans (first_neutral _))

theorem three_turns (p : Term) : partner a (partner c (partner a p)) ≃ₛ partner (a ◇ a) p := by
  change (a ◇ a) ◇ mirror ((c ◇ c) ◇ mirror (partner a p)) ≃ₛ _
  rw [mirror, reverse_twice]
  have e : mirror (c ◇ c) ◇ partner a p ≃ₛ partner a p :=
    (Eqv.pair cc (.refl _)).trans (first_neutral _)
  exact (Eqv.pair (.refl _) e).trans (Eqv.assoc _ _ _).symm

theorem square_returns (p : Term) :
    partner a (partner c (partner a (partner (a ◇ a) p))) ≃ₛ p :=
  (three_turns _).trans (partner_involution _ _)

theorem partner_bit (hq : Respects q) (u p : Term) :
    bit q u (gap p u) = xor (q p) (q (partner u p)) := by
  have fg : gap p u ◇ u ≃ₛ p := place _ _
  rw [bit, hq _ _ fg, hq _ _ (partner_input u p)]

theorem cancel_square (p r s t : Bool) :
    xor (xor p r) (xor (xor r s) (xor (xor s t) (xor t p))) = false := by
  cases p <;> cases r <;> cases s <;> cases t <;> rfl

theorem reader_squares (hq : Respects q) : Squares (fromReader q) := by
  intro p
  simp only [square, fromReader, panel, layout, partner_bit hq,
    hq _ _ (square_returns p), cancel_square]

theorem pair_realization (ok : WellFormed F) :
    ∃ q : Reader, Respects q ∧ (∀ x, F .first x = bit q c x) ∧
      (∀ x, F .second x = bit q a x) := by
  have small : ¬ AtLeastThree Bool := by
    rintro ⟨i, j, k, ij, ik, jk⟩
    revert ij ik jk
    cases i <;> cases j <;> cases k <;> decide
  let H := fun i : Bool => if i then F .second else F .first
  have valid : ∀ i, ValidRow (H i) := by
    intro i
    cases i
    · exact ok .first
    · exact ok .second
  obtain ⟨t, ht, rows⟩ := (small_patterns sharp_pair.1 small H).mpr valid
  exact ⟨t, ht, rows false, rows true⟩

theorem same_remaining {x y tail : Bool} (hx : xor x tail = false) (hy : xor y tail = false) :
    x = y := by
  revert hx hy
  cases x <;> cases y <;> cases tail <;> decide

theorem recover_third (ok : WellFormed F) (sq : Squares F) (hq : Respects q)
    (left : ∀ x, F .first x = bit q c x) (middle : ∀ x, F .second x = bit q a x) (x : Term) :
    F .third x = bit q (a ◇ a) x := by
  let p := x ◇ (a ◇ a)
  have e : gap p (a ◇ a) ≃ₛ x := undo_common _ _
  have prescribed := sq p
  have actual := reader_squares hq p
  simp only [square, left, middle] at prescribed
  simp only [square, fromReader, panel, layout] at actual
  exact ((ok .third).1 _ _ (.inl e)).symm.trans
    ((same_remaining prescribed actual).trans (bit_congr hq (.refl _) e))

theorem complete_squares (F : Pattern) :
    Allows panel F ↔ WellFormed F ∧ Squares F := by
  constructor
  · intro h
    have ok := valid_of_allows h
    obtain ⟨q, hq, rows⟩ := h
    have eq : F = fromReader q := funext (fun i => funext (rows i))
    exact ⟨ok, eq.symm ▸ reader_squares hq⟩
  · rintro ⟨ok, sq⟩
    obtain ⟨q, hq, left, middle⟩ := pair_realization ok
    refine ⟨q, hq, fun i => ?_⟩
    cases i with
    | first => exact left
    | second => exact middle
    | third => exact recover_third ok sq hq left middle

theorem reference_squares (F : Pattern) :
    Possible a c a (a ◇ a) F ↔ WellFormed F ∧ Squares F :=
  (reference_allows F).trans (complete_squares F)

/- List descriptions permit repetitions. Every entry means one slot and
   one unordered input, through ValidRow and the comparison rule bit_same. -/
abbrev Cell := Slot × Term

def FitsCell (F : Pattern) (q : Reader) (j : Cell) : Prop :=
  F j.1 j.2 = fromReader q j.1 j.2

def Joint (F : Pattern) (L : List Cell) : Prop :=
  ∃ q : Reader, Respects q ∧ ∀ j ∈ L, FitsCell F q j

def Local (k : Nat) (F : Pattern) : Prop :=
  ∀ L : List Cell, L.length ≤ k → Joint F L

def squareCells (p : Term) : List Cell :=
  let r := partner (a ◇ a) p
  let s := partner a r
  let t := partner c s
  [(.third, gap p (a ◇ a)), (.second, gap r a), (.first, gap s c), (.second, gap t a)]

theorem joint_square (p : Term) (h : Joint F (squareCells p)) : square F p = false := by
  obtain ⟨q, hq, hit⟩ := h
  let r := partner (a ◇ a) p
  let s := partner a r
  let t := partner c s
  have first := hit (.third, gap p (a ◇ a)) (by simp [squareCells])
  have second := hit (.second, gap r a) (by simp [squareCells, r])
  have third := hit (.first, gap s c) (by simp [squareCells, s, r])
  have last := hit (.second, gap t a) (by simp [squareCells, t, s, r])
  simp only [FitsCell] at first second third last
  change xor (F .third (gap p (a ◇ a)))
    (xor (F .second (gap r a)) (xor (F .first (gap s c)) (F .second (gap t a)))) = false
  rw [first, second, third, last]
  exact reader_squares hq p

theorem four_local (ok : WellFormed F) : Local 4 F ↔ Possible a c a (a ◇ a) F := by
  constructor
  · intro h
    exact (reference_squares F).mpr ⟨ok, fun p => joint_square p (h _ (Nat.le_refl 4))⟩
  · intro h L _
    obtain ⟨q, hq, rows⟩ := (reference_allows F).mp h
    exact ⟨q, hq, fun j _ => rows j.1 j.2⟩

/- One positive entry, on C at the class of AAAA up to reflection. -/
def fourA := (a ◇ a) ◇ (a ◇ a)

def isolated : Pattern
  | .first => fun x => decide (normal x = normal fourA ∨ normal (mirror x) = normal fourA)
  | .second => blank
  | .third => blank

theorem blank_valid : ValidRow blank := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem isolated_on (x : Term) : isolated .first x = true ↔ SameTest x fourA := by
  have turn : mirror x ≃ₛ fourA ↔ x ≃ₛ mirror fourA := by
    constructor <;> intro h <;> have r := mirror_congr h <;> rw [reverse_twice] at r <;> exact r
  rw [isolated, decide_eq_true_iff, ← normal_iff, ← normal_iff, turn, SameTest]

theorem isolated_valid : WellFormed isolated := by
  intro i
  cases i with
  | second | third => exact blank_valid
  | first =>
    constructor
    · intro x y same
      rcases same with h|h
      · simp only [isolated, (normal_iff _ _).mp h, (normal_iff _ _).mp (mirror_congr h)]
      · have flip := (normal_iff _ _).mp (mirror_congr h)
        rw [reverse_twice] at flip
        simp only [isolated, (normal_iff _ _).mp h, flip, or_comm]
    · intro x h
      simp only [isolated, (normal_iff _ _).mp h, (normal_iff _ _).mp (mirror_congr h)]
      decide

def sixA := fourA ◇ (a ◇ a)

/-- Start at the AA step of the four-entry example. The listed intermediate
    spellings are equivalent to BB, AAAA and BBBB in that order. -/
theorem concrete_return :
    let r := partner (a ◇ a) sixA
    let s := partner a r
    let t := partner c s
    r ≃ₛ b ◇ b ∧ s ≃ₛ fourA ∧ t ≃ₛ mirror fourA ∧ partner a t ≃ₛ sixA := by
  simp only [normal_iff]
  decide

theorem violated_square : square isolated sixA = true := by decide

theorem four_fail : ¬ Joint isolated (squareCells sixA) :=
  fun h => Bool.noConfusion (violated_square.symm.trans (joint_square _ h))

theorem isolated_impossible : ¬ Possible a c a (a ◇ a) isolated :=
  fun h => Bool.noConfusion (violated_square.symm.trans (((reference_squares _).mp h).2 sixA))

/-- On two different rows, prescribe one bright row and one dark row. -/
theorem two_bits (ne : ¬ u ≃ₛ v) (nx : ¬ x ≃ₛ c) (y : Term) :
    ∃ q : Reader, Respects q ∧ bit q u x = true ∧ bit q v y = false := by
  let U : Lane := ⟨u, bright, bright_valid⟩
  let V : Lane := ⟨v, blank, blank_valid⟩
  obtain ⟨f, hf, pos, neg⟩ := realize_lanes (U := U) (V := V) ne
  have on : bright x = true := decide_eq_true (fun h => nx ((normal_iff _ _).mpr h))
  exact ⟨f, hf, (pos x).trans on, neg y⟩

theorem xor_reader (q r : Reader) (u x : Term) :
    bit (delta q r) u x = xor (bit q u x) (bit r u x) := by
  unfold bit delta
  cases q (x ◇ u) <;> cases q (mirror x ◇ u) <;>
    cases r (x ◇ u) <;> cases r (mirror x ◇ u) <;> rfl

def gate (t : Bool) (q : Reader) : Reader := if t then q else blank

theorem gate_ok (hq : Respects q) (t : Bool) : Respects (gate t q) := by
  cases t
  · exact one_answer.1
  · exact hq

theorem gated_bit (q : Reader) (t : Bool) (u x : Term) :
    bit (gate t q) u x = (t && bit q u x) := by cases t <;> rfl

/-- If the pattern 100 cannot occur, the three entries obey the universal
    triangle identity. The proof eliminates the last two bits by XOR with
    realized 110 and 101 records. -/
theorem missing_pattern (uv : ¬ u ≃ₛ v) (uw : ¬ u ≃ₛ w) (nx : ¬ x ≃ₛ c)
    (absent : ¬ ∃ q : Reader, Respects q ∧ bit q u x = true ∧ bit q v y = false ∧
      bit q w z = false) : Universal u v w x y z := by
  have dark (q : Reader) (hq : Respects q) (hy : bit q v y = false)
      (hz : bit q w z = false) : bit q u x = false :=
    (Bool.not_eq_true _).mp (fun e => absent ⟨q, hq, e, hy, hz⟩)
  obtain ⟨f, hf, fx, fz⟩ := two_bits uw nx z
  obtain ⟨g, hg, gx, gy⟩ := two_bits uv nx y
  have fy : bit f v y = true := by
    cases e : bit f v y
    · exact False.elim (absent ⟨f, hf, fx, e, fz⟩)
    · rfl
  have gz : bit g w z = true := by
    cases e : bit g w z
    · exact False.elim (absent ⟨g, hg, gx, gy, e⟩)
    · rfl
  intro t ht
  let r := delta (delta t (gate (bit t v y) f)) (gate (bit t w z) g)
  have hr : Respects r :=
    delta_respects (delta_respects ht (gate_ok hf _)) (gate_ok hg _)
  have ry : bit r v y = false := by simp [r, xor_reader, gated_bit, fy, gy]
  have rz : bit r w z = false := by simp [r, xor_reader, gated_bit, fz, gz]
  have off := dark r hr ry rz
  simpa [r, xor_reader, gated_bit, fx, gx, parity] using off

theorem isolated_sorted (x y z : Term) :
    ∃ q : Reader, Respects q ∧ FitsCell isolated q (.first, x) ∧
      FitsCell isolated q (.second, y) ∧ FitsCell isolated q (.third, z) := by
  cases ex : isolated .first x with
  | false => exact ⟨blank, one_answer.1, ex, rfl, rfl⟩
  | true =>
    have nx : ¬ x ≃ₛ c :=
      fun h => Bool.noConfusion (ex.symm.trans ((isolated_valid .first).2 _ h))
    have sep := hidden_unit.1
    apply Classical.byContradiction
    intro failed
    have not100 : ¬ ∃ q : Reader, Respects q ∧ bit q c x = true ∧ bit q a y = false ∧
        bit q (a ◇ a) z = false := by
      rintro ⟨q, hq, first, second, third⟩
      exact failed ⟨q, hq, ex.trans first.symm, second.symm, third.symm⟩
    have ny : ¬ y ≃ₛ c := by
      intro neutral
      obtain ⟨q, hq, first, third⟩ := two_bits sep.2.1 nx z
      exact not100 ⟨q, hq, first, bit_trivial hq neutral, third⟩
    have nz : ¬ z ≃ₛ c := by
      intro neutral
      obtain ⟨q, hq, first, second⟩ := two_bits sep.1 nx y
      exact not100 ⟨q, hq, first, second, bit_trivial hq neutral⟩
    have univ := missing_pattern sep.1 sep.2.1 nx not100
    have atFirst := ((inputs_iff sep ⟨nx, ny, nz⟩).mp univ).1
    have hit := (isolated_on x).mp ex
    rcases hit with hit|hit <;> rcases atFirst with arrow|arrow <;>
      have e := (normal_iff _ _).mp (hit.symm.trans arrow) <;> revert e <;> decide

theorem isolated_pair (i j : Slot) (hne : ¬ panel i ≃ₛ panel j) :
    ∃ q : Reader, Respects q ∧ (∀ x, FitsCell isolated q (i, x)) ∧
      (∀ y, FitsCell isolated q (j, y)) := by
  let U : Lane := ⟨panel i, isolated i, isolated_valid i⟩
  let V : Lane := ⟨panel j, isolated j, isolated_valid j⟩
  obtain ⟨q, hq, left, right⟩ := realize_lanes (U := U) (V := V) hne
  exact ⟨q, hq, fun x => (left x).symm, fun y => (right y).symm⟩

theorem isolated_three_cells (i j k : Cell) :
    ∃ q : Reader, Respects q ∧ FitsCell isolated q i ∧
      FitsCell isolated q j ∧ FitsCell isolated q k := by
  obtain ⟨i, x⟩ := i
  obtain ⟨j, y⟩ := j
  obtain ⟨k, z⟩ := k
  have sep := hidden_unit.1
  obtain ⟨f, hf, f₁, f₂⟩ := isolated_pair .first .second sep.1
  obtain ⟨g, hg, g₁, g₃⟩ := isolated_pair .first .third sep.2.1
  cases i <;> cases j <;> cases k
  all_goals first
    | exact ⟨blank, one_answer.1, rfl, rfl, rfl⟩
    | solve | refine ⟨f, hf, ?_, ?_, ?_⟩ <;> (first | apply f₁ | apply f₂)
    | solve | refine ⟨g, hg, ?_, ?_, ?_⟩ <;> (first | apply g₁ | apply g₃)
    | skip
  · exact isolated_sorted x y z
  · obtain ⟨q, hq, l, m, r⟩ := isolated_sorted x z y
    exact ⟨q, hq, l, r, m⟩
  · obtain ⟨q, hq, l, m, r⟩ := isolated_sorted y x z
    exact ⟨q, hq, m, l, r⟩
  · obtain ⟨q, hq, l, m, r⟩ := isolated_sorted z x y
    exact ⟨q, hq, m, r, l⟩
  · obtain ⟨q, hq, l, m, r⟩ := isolated_sorted y z x
    exact ⟨q, hq, r, l, m⟩
  · obtain ⟨q, hq, l, m, r⟩ := isolated_sorted z y x
    exact ⟨q, hq, r, m, l⟩

theorem isolated_three : Local 3 isolated := by
  intro L h
  cases L with
  | nil => exact ⟨blank, one_answer.1, fun _ e => False.elim (List.not_mem_nil e)⟩
  | cons i t =>
    cases t with
    | nil =>
      obtain ⟨q, hq, hi, _, _⟩ := isolated_three_cells i i i
      exact ⟨q, hq, by simp [hi]⟩
    | cons j t =>
      cases t with
      | nil =>
        obtain ⟨q, hq, hi, hj, _⟩ := isolated_three_cells i j i
        exact ⟨q, hq, by simp [hi, hj]⟩
      | cons k t =>
        cases t with
        | nil =>
          obtain ⟨q, hq, hi, hj, hk⟩ := isolated_three_cells i j k
          exact ⟨q, hq, by simp [hi, hj, hk]⟩
        | cons l t => simp at h

def SufficientSize (n : Nat) : Prop :=
  ∀ F : Pattern, WellFormed F → Local n F → Possible a c a (a ◇ a) F

theorem exact_width (n : Nat) : SufficientSize n ↔ 4 ≤ n := by
  constructor
  · intro enough
    apply Nat.le_of_not_lt
    intro smaller
    have small : Local n isolated := fun L h =>
      isolated_three L (Nat.le_trans h (Nat.le_of_lt_succ smaller))
    exact isolated_impossible (enough _ isolated_valid small)
  · intro le H ok localH
    exact (four_local ok).mp (fun L h => localH L (Nat.le_trans h le))

end Splitting.Panels
