import Observations.Columns

/-! Positive word lifts of additive maps. Literal commutation compares
the two lists up to permutation before any declaration can be used. -/
namespace Observations.Tables
variable {α : Type} {S : α → List α → Prop} {f : List α → List α}

structure LiftMap (S : α → List α → Prop) (f : List α → List α) : Prop where
  pos : ∀ x, x ≠ [] → f x ≠ []
  congr : ∀ x y, x ≠ [] → y ≠ [] → Eqw S x y → Eqw S (f x) (f y)
  plus : ∀ x y, x ≠ [] → y ≠ [] → Eqw S (f (x++y)) (f x ++ f y)

theorem from_letters (h : LiftMap S f) (σ : α → List α) (e : ∀ a, Eqw S (σ a) (f [a]))
    (x : List α) (l : x ≠ []) : Eqw S (x.flatMap σ) (f x) := by
  induction x with
  | nil => contradiction
  | cons a x i =>
    rw [List.flatMap_cons]
    by_cases p : x = []
    · rw [p,List.flatMap_nil,List.append_nil]
      exact e _
    exact (both (e a) (i p)).chain (h.plus [a] x (by simp) p).back

theorem word_lift (h : LiftMap S f) :
    ∃ σ : α → List α, (∀ a, σ a ≠ []) ∧ (∀ x, x ≠ [] → Eqw S (x.flatMap σ) (f x)) ∧
      ∀ x y, x ≠ [] → y ≠ [] → Eqw S x y → Eqw S (x.flatMap σ) (y.flatMap σ) := by
  let σ := fun a => f [a]
  have g := from_letters h σ (fun a => same _)
  exact ⟨σ,fun a => h.pos _ (by simp),g,fun x y l r e =>
    (g x l).chain ((h.congr _ _ l r e).chain (g y r).back)⟩

variable [DecidableEq α]

def coefficient (σ : α → List α) (i j : α) := number (σ j) i

theorem count_substitution (T : Book α) (σ : α → List α) (i : α) (s : List α) :
    number (s.flatMap σ) i = dot T.nodes (coefficient σ i) (number s) := by
  induction s with
  | nil =>
    rw [List.flatMap_nil,dot_null _ (by intros; simp [number])]
    rfl
  | cons x s ih =>
    have e : number (x::s) = fun j => unitAt x j + number s j :=
      funext (fun j => (number_add [x] s j).trans (by rw [number_one]))
    rw [List.flatMap_cons,number_add,ih,e,dot_add,dot_unit T.nodup (T.all x)]
    rfl

theorem matrix_rule (T : Book α) (σ : α → List α) :
    (∀ x, ((T.children x).flatMap σ).Perm ((σ x).flatMap T.children)) ↔
    ∀ i j, dot T.nodes (coefficient σ i) (number (T.children j)) =
      dot T.nodes (coefficient T.children i) (number (σ j)) := by
  constructor
  · intro p i j
    rw [← count_substitution,← count_substitution]
    exact congrArg Int.ofNat ((p j).count_eq i)
  intro e x
  apply List.perm_iff_count.mpr
  intro i
  have l := e i x
  rw [← count_substitution,← count_substitution] at l
  exact Int.ofNat_inj.mp l

omit [DecidableEq α] in
theorem word_commutes (T : Book α) (σ : α → List α)
    (e : ∀ x, ((T.children x).flatMap σ).Perm ((σ x).flatMap T.children)) (x : List α) :
    ((x.flatMap T.children).flatMap σ).Perm ((x.flatMap σ).flatMap T.children) := by
  induction x with
  | nil => exact .refl _
  | cons a x ih =>
    simp only [List.flatMap_cons,List.flatMap_append]
    exact (e a).append ih

end Observations.Tables
