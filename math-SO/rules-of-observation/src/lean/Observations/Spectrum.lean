import Observations.Witnesses

/-! Measure the reduced run after the trades. Enumerate the successful repetition
    tests, with the witness free to face either way. -/
namespace Observations.Signed
open Term Form Run

def formLength : Form → Nat
  | mid => 0
  | pos r | neg r => sizeOfRun r

def lengthOf (x : Term) := formLength (normal x)

theorem length_congr {d e : Term} (h : d ≃ₛ e) : lengthOf d = lengthOf e :=
  congrArg formLength ((normal_iff d e).mp h)

theorem length_zero (x : Term) : lengthOf x = 0 ↔ x ≃ₛ c := by
  rw [normal_iff]
  change formLength (normal x) = 0 ↔ normal x = mid
  cases normal x with
  | mid => simp [formLength]
  | pos r | neg r => simp [formLength, Nat.ne_of_gt (size_positive r)]

theorem stitch_size (r s : Run) : sizeOfRun (stitch r s) = sizeOfRun r + sizeOfRun s := by
  induction s <;> simp_all [stitch, sizeOfRun, Nat.add_assoc]

theorem copies_size (r s : Run) : sizeOfRun (copiesOf r s) = sizeOfRun r * sizeOfRun s := by
  induction r <;> simp_all [copiesOf, sizeOfRun, stitch_size, Nat.succ_mul]

theorem length_action (d x : Term) : lengthOf (act d x) = lengthOf d * lengthOf x := by
  unfold lengthOf
  rw [trace_correct]
  cases normal d <;> cases normal x <;> simp [traceShape, formLength, copies_size]

/-- At positive h the syntax consists of h copies of the same variable. -/
def Success (d : Term) (h : Nat) : Prop :=
  0 < h ∧ ScalarWitness d (runOf a (rod (h - 1)))

theorem act_repetition (x : Term) (r : Run) : act (runOf a r) x = runOf x r := by
  induction r <;> simp_all [runOf,act]

theorem success_question (d : Term) (h : Nat) :
    Success d h ↔ 0 < h ∧ ∃ x, ¬ x ≃ₛ c ∧ law d x x ≃ₛ runOf x (rod (h-1)) := by
  simp only [Success,ScalarWitness,act_repetition]

theorem success_iff (d : Term) (h : Nat) :
    Success d h ↔ 0 < h ∧ lengthOf d ∣ h := by
  rw [Success,scalar_witness_iff]
  by_cases hh : 0 < h
  · have target : sizeOfRun (rod (h-1)) = h := by rw [size_rod]; omega
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨x,_,eq⟩
      have sz := length_congr eq
      rw [length_action] at sz
      change _ = formLength (normal (showForm (pos (rod (h-1))))) at sz
      rw [normal_show,formLength,target] at sz
      exact ⟨lengthOf x,sz.symm⟩
    · rintro ⟨q,eq⟩
      have qpos : 0 < q := by
        apply Nat.pos_of_ne_zero
        intro e
        rw [e, Nat.mul_zero] at eq
        omega
      have qsize : sizeOfRun (rod (q-1)) = q := by rw [size_rod]; omega
      unfold lengthOf at eq
      cases hd : normal d with
      | mid =>
        rw [hd,formLength, Nat.zero_mul] at eq
        omega
      | pos r =>
        rw [hd,formLength] at eq
        refine ⟨showForm (pos (rod (q-1))), ?_, ?_⟩
        · rw [normal_iff, normal_show]; intro e; contradiction
        · apply (unique_form _ (pos (rod (h-1)))).mpr
          rw [trace_correct,hd,normal_show,traceShape]
          exact congrArg pos (run_unique (by rw [copies_size,qsize,target,eq]))
      | neg r =>
        rw [hd,formLength] at eq
        refine ⟨showForm (neg (rod (q-1))), ?_, ?_⟩
        · rw [normal_iff, normal_show]; intro e; contradiction
        · apply (unique_form _ (pos (rod (h-1)))).mpr
          rw [trace_correct,hd,normal_show,traceShape]
          exact congrArg pos (run_unique (by rw [copies_size,qsize,target,eq]))
  · simp [hh]


theorem success_unique {d : Term} {h : Nat} {x y : Term}
    (hd : ¬ d ≃ₛ c) (hx : ¬ x ≃ₛ c) (hy : ¬ y ≃ₛ c)
    (ex : law d x x ≃ₛ runOf x (rod (h-1)))
    (ey : law d y y ≃ₛ runOf y (rod (h-1))) : x ≃ₛ y := by
  rw [← act_repetition] at ex ey
  exact (faithful d hd x y).mp
    (((scalar_cancel hx _ _).mp ex).trans ((scalar_cancel hy _ _).mp ey).symm)

theorem first_success {d : Term} (hd : ¬ d ≃ₛ c) :
    Success d (lengthOf d) ∧ ∀ h, Success d h → lengthOf d ≤ h := by
  have hp := Nat.pos_of_ne_zero (mt (length_zero d).mp hd)
  refine ⟨(success_iff _ _).mpr ⟨hp, Nat.dvd_refl _⟩,fun h ok => ?_⟩
  have v := (success_iff _ _).mp ok
  exact Nat.le_of_dvd v.1 v.2

theorem none_neutral {d : Term} (hd : d ≃ₛ c) (h : Nat) : ¬ Success d h := by
  rw [success_iff,(length_zero d).mpr hd,Nat.zero_dvd]
  omega

theorem success_one (d : Term) : Success d 1 ↔ HasUnit d := by
  rw [success_question]
  exact (and_iff_right (by decide : 0 < 1)).trans (nonzero_idempotent_iff_unit d)

theorem successes_changed : Success a 1 ∧ ¬ Success (a ◇ a) 1 ∧
    Success (a ◇ a) 2 ∧ Success (b ◇ b) 2 := by
  simp only [success_iff]
  decide

theorem backwards {x : Term} (hx : ¬ x ≃ₛ c)
    (h : law (b ◇ b) x x ≃ₛ x ◇ x) : x ≃ₛ b := by
  exact success_unique (h := 2) (d := b ◇ b)
    (by rw [normal_iff]; decide) hx (by rw [normal_iff]; decide) h
    (by rw [normal_iff]; decide)

end Observations.Signed
