import Observations.Instructions

/-! An obstruction proved before choosing any coordinates. -/
namespace Observations.Signed
open Term Form Run

inductive Recipe where
  | first | second
  | fixed (x : Term)
  | paste (r s : Recipe)

def eval : Recipe → Term → Term → Term
  | .first, x, _ => x
  | .second, _, y => y
  | .fixed z, _, _ => z
  | .paste r s, x, y => eval r x y ◇ eval s x y


/- a visibly positive surplus gives an internal obstruction to a fixed
   finite list of outputs. -/
inductive Pure : Term → Prop where
  | letter : Pure a
  | pair {x y} : Pure x → Pure y → Pure (x ◇ y)

theorem forward {x} (p : Pure x) (s : Form)
    (start : s = mid ∨ ∃ r, s = pos r) : ∃ t, feed x s = pos t := by
  induction p generalizing s with
  | letter =>
    rcases start with hs | ⟨r, hs⟩
    · cases hs
      exact ⟨tip, rfl⟩
    · cases hs
      exact ⟨more r, rfl⟩
  | @pair x y _ _ hx hy =>
    exact hy (feed x s) (.inr (hx s start))

theorem pure_separated {x} (p : Pure x) : ¬ Eqv x c := by
  intro h
  obtain ⟨r, hr⟩ := forward p mid (.inl rfl)
  have bad : pos r = mid := hr.symm.trans (invariant h mid)
  cases bad

def Below (u v : Term) : Prop := ∃ w, Pure w ∧ Eqv (u ◇ w) v

theorem never_equal {u v} (below : Below u v) : ¬ Eqv u v := by
  intro h
  obtain ⟨w, p, hw⟩ := below
  have cancelHere : Eqv (w ◇ u) (c ◇ u) :=
    (Eqv.swap _ _).trans (hw.trans (h.symm.trans (first_neutral u).symm))
  exact pure_separated p (cancel cancelHere)

theorem raise {u v z} (h : Below u v) (k : Below v z) : Below u z := by
  obtain ⟨r, pr, hr⟩ := h
  obtain ⟨s, ps, hs⟩ := k
  exact ⟨r ◇ s, .pair pr ps, (Eqv.assoc _ _ _).symm.trans
    ((Eqv.pair hr (.refl s)).trans hs)⟩

theorem raise_pair {x y u v} (h : Below x y) (k : Below u v) :
    Below (x ◇ u) (y ◇ v) := by
  obtain ⟨r, pr, hr⟩ := h
  obtain ⟨s, ps, hs⟩ := k
  exact ⟨r ◇ s, .pair pr ps, (shuffle _ _ _ _).trans (Eqv.pair hr hs)⟩

theorem pure_product {x y} (px : Pure x) (py : Pure y) : Pure (act x y) := by
  induction px with
  | letter => exact py
  | pair _ _ hu hv => exact Pure.pair hu hv

theorem raise_product {x y z} (h : Below x y) (p : Pure z) :
    Below (act x z) (act y z) := by
  obtain ⟨r, pr, hr⟩ := h
  exact ⟨act r z, pure_product pr p, change_code hr z⟩

def coverTerm : Term → Term
  | a | b | c => a ◇ a
  | join u v => coverTerm u ◇ coverTerm v

theorem cover_positive (z) : Pure (coverTerm z) := by
  induction z with
  | a | b | c => exact Pure.pair .letter .letter
  | join _ _ hu hv => exact Pure.pair hu hv

theorem fixed_below {u} (h : Pure u) (z) :
    Below z (act (coverTerm z) (a ◇ u)) := by
  let x := a ◇ u
  have px : Pure x := Pure.pair .letter h
  induction z with
  | a => exact ⟨u ◇ x, .pair h px, (Eqv.assoc a u x).symm⟩
  | b =>
    have cancelBA : Eqv (b ◇ a) c := (Eqv.swap _ _).trans Eqv.splitC.symm
    exact ⟨a ◇ (x ◇ x), .pair .letter (.pair px px),
      (Eqv.assoc _ _ _).symm.trans ((Eqv.pair cancelBA (.refl _)).trans (first_neutral _))⟩
  | c => exact ⟨x ◇ x, .pair px px, first_neutral _⟩
  | join _ _ hu hv => exact raise_pair hu hv

def coverRecipe : Recipe → Term
  | .first | .second => a ◇ a
  | .fixed z => coverTerm z
  | .paste r s => coverRecipe r ◇ coverRecipe s

theorem recipe_positive (r) : Pure (coverRecipe r) := by
  induction r with
  | first | second => exact Pure.pair .letter .letter
  | fixed z => exact cover_positive z
  | paste _ _ hr hs => exact Pure.pair hr hs

theorem recipe_below {u} (h : Pure u) (r) :
    Below (eval r (a ◇ u) (a ◇ u)) (act (coverRecipe r) (a ◇ u)) := by
  induction r with
  | first | second => exact ⟨a ◇ u, .pair .letter h, Eqv.refl _⟩
  | fixed z => exact fixed_below h z
  | paste _ _ hr hs => exact raise_pair hr hs

def coverList : List Recipe → Term
  | [] => a
  | r :: rs => coverRecipe r ◇ coverList rs

theorem list_positive (rs) : Pure (coverList rs) := by
  induction rs with
  | nil => exact Pure.letter
  | cons r _ ih => exact Pure.pair (recipe_positive r) ih

theorem member_below (rs : List Recipe) (r) (hr : r ∈ rs) :
    Below (coverRecipe r) (coverList rs) := by
  induction rs with
  | nil => cases hr
  | cons s ss ih =>
    cases hr with
    | head => exact ⟨coverList ss, list_positive ss, Eqv.refl _⟩
    | tail _ ht =>
      exact raise (ih ht) ⟨coverRecipe s, recipe_positive s, Eqv.swap _ _⟩

theorem internal_obstruction (rs : List Recipe) :
    ∃ x : Term, Pure x ∧ ∀ r ∈ rs, ¬ Eqv (eval r x x) (act x x) := by
  let u := coverList rs
  let x := a ◇ u
  have pu : Pure u := list_positive rs
  have px : Pure x := Pure.pair .letter pu
  have hx : Below u x := ⟨a, Pure.letter, Eqv.swap _ _⟩
  refine ⟨x, px, ?_⟩
  intro r hr
  have slope : Below (coverRecipe r) x := raise (member_below rs r hr) hx
  exact never_equal (raise (recipe_below pu r) (raise_product slope px))

end Observations.Signed
