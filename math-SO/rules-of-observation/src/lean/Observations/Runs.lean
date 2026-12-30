import Observations.Instructions

/-! The action on normal forms, carried from Foundations. -/
namespace Observations.Signed
open Term Form Run

theorem nesting_action (p q x : Term) : act (act p q) x ≃ₛ act p (act q x) := by
  induction p with
  | a => exact .refl _
  | b =>
    exact (interchange _ _).trans ((must_reverse (lawful _) q).trans
      (mirror_congr (interchange x q)))
  | c => exact .refl _
  | join _ _ hu hv => exact .pair hu hv

theorem join_code (p q x : Term) : act (p ◇ q) x = act p x ◇ act q x := rfl

theorem acted_mirror (p x : Term) : act (mirror p) x ≃ₛ mirror (act p x) :=
  (interchange _ _).trans ((must_reverse (lawful _) p).trans (mirror_congr (interchange x p)))

def stitch : Run → Run → Run
  | r, tip => more r
  | r, more s => more (stitch r s)

def copiesOf : Run → Run → Run
  | tip, s => s
  | more r, s => stitch (copiesOf r s) s

theorem joining_runs (x : Term) (r s : Run) :
    runOf x r ◇ runOf x s ≃ₛ runOf x (stitch r s) := by
  induction s with
  | tip => exact .refl _
  | more s ih => exact (Eqv.assoc _ _ _).symm.trans (.pair ih (.refl _))

theorem copies_tip (r s : Run) : copiesOf r s = tip ↔ r = tip ∧ s = tip := by
  cases r with
  | tip => simp [copiesOf]
  | more r => cases s <;> simp [copiesOf,stitch]

theorem mirror_run (x : Term) (s : Run) :
    mirror (runOf x s) = runOf (mirror x) s := by
  induction s <;> simp_all [runOf,mirror]

theorem substitute_run (u v w : Term) (r s : Run)
    (h : act u (runOf v s) = runOf w s) :
    act (runOf u r) (runOf v s) ≃ₛ runOf w (copiesOf r s) := by
  induction r with
  | tip => rw [copiesOf,runOf,h]; exact .refl _
  | more r ih =>
    rw [copiesOf,runOf,act,h]
    exact (Eqv.pair ih (.refl _)).trans (joining_runs _ _ _)

def traceShape : Form → Form → Form
  | mid, _ | _, mid => mid
  | pos r, pos s | neg r, neg s => pos (copiesOf r s)
  | pos r, neg s | neg r, pos s => neg (copiesOf r s)

theorem trace_show (u v : Form) :
    act (showForm u) (showForm v) ≃ₛ showForm (traceShape u v) := by
  cases u with
  | mid => exact .refl _
  | pos r =>
    cases v with
    | mid => exact act_neutral _
    | pos s => exact substitute_run a a a r s rfl
    | neg s => exact substitute_run a b b r s rfl
  | neg r =>
    cases v with
    | mid => exact act_neutral _
    | pos s => exact substitute_run b a b r s (mirror_run a s)
    | neg s => exact substitute_run b b a r s (mirror_run b s)

theorem trace_correct (x y : Term) :
    normal (act x y) = traceShape (normal x) (normal y) :=
  (unique_form _ _).mp ((change_code (reduces x) y).trans
    ((change_data _ (reduces y)).trans (trace_show _ _)))

theorem no_zero (x y : Term) : act x y ≃ₛ c ↔ x ≃ₛ c ∨ y ≃ₛ c := by
  rw [normal_iff,trace_correct,normal_iff,normal_iff]
  change traceShape _ _ = mid ↔ _ = mid ∨ _ = mid
  cases normal x <;> cases normal y <;> simp [traceShape]

theorem build_mark (x y : Term) :
    act x y ≃ₛ a ↔ (x ≃ₛ a ∧ y ≃ₛ a) ∨ (x ≃ₛ b ∧ y ≃ₛ b) := by
  simp only [normal_iff, trace_correct]
  change traceShape _ _ = pos tip ↔ (_ = pos tip ∧ _ = pos tip) ∨ (_ = neg tip ∧ _ = neg tip)
  cases normal x <;> cases normal y <;> simp [traceShape,copies_tip]

theorem faithful (p : Term) (hp : ¬ p ≃ₛ c) (x y : Term) :
    act p x ≃ₛ act p y ↔ x ≃ₛ y := by
  refine ⟨fun h => ?_, change_data p⟩
  have z : act p (x ◇ mirror y) ≃ₛ c :=
    (join_data p _ _).trans
      ((Eqv.pair h (must_reverse (lawful p) y)).trans (opposite _))
  have e := inverse_unique (((no_zero _ _).mp z).resolve_left hp)
  simpa only [reverse_twice] using mirror_congr e.symm

end Observations.Signed
