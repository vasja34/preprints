import Observations.NextWidth

/-! A separation criterion with permissions. The witness is a single
permitted shift, even when the separating test uses many Boolean operations. -/
namespace Observations
variable {α : Type} {M : Menu α} {P : α → Prop} {R : List α → Prop}
variable {x y : Obj α} {m k t : Nat}

def SameWindows (M : Menu α) (P : α → Prop) (x y : Obj α) :=
  ∀ w, (∀ a ∈ w, P a) → SameTwo M (x.side ++ w) (y.side ++ w)

theorem no_difference (g : Generated M P R) (h : SameWindows M P x y) :
    R x.side ↔ R y.side := by
  induction g generalizing x y with
  | top => exact Iff.rfl
  | base => simpa using (h [] (by simp)).1
  | close => simpa using (h [] (by simp)).2
  | neg _ ih => exact not_congr (ih h)
  | both _ _ i j => exact and_congr (i h) (j h)
  | @shiftBy w _ p _ ih =>
    apply ih (x:=shift x 0 w) (y:=shift y 0 w)
    intro v f
    simpa only [shift,List.append_assoc] using h (w++v)
      (fun a l => (List.mem_append.mp l).elim (p a) (f a))
  | change _ e ih => exact (e _).symm.trans ((ih h).trans (e _))

theorem window_test (hm : 2 ≤ m) (d : m+3 ≤ 2^t) (a : x.level=m) (b : y.level=m)
    (g : Generated M P R) (z : ¬Separates M m P (m+3) t x y) : R x.side ↔ R y.side := by
  obtain ⟨q,p,f⟩ := realize_gen hm d g
  rw [← f x a,← f y b]
  exact ⟨fun l => Classical.byContradiction fun r => z ⟨q,p,l,r⟩,
    fun r => Classical.byContradiction fun l => z (reverse_question ⟨q,p,r,l⟩)⟩

theorem next_pair (hm : 2 ≤ m) (d : m+3 ≤ 2^t) (a : x.level=m) (b : y.level=m) :
    Separates M m P (m+3) t x y ↔ ¬SameWindows M P x y := by
  constructor
  · rintro ⟨q,p,l,r⟩ h
    have e := no_difference (generated_at hm p (Nat.le_refl _) M m (Nat.le_refl _)) h
    subst m
    have g : atLevel x.level (by omega) y.side = y := by
      cases y; simp only [atLevel,Obj.mk.injEq,and_true]; exact b.symm
    rw [g] at e
    exact r (e.mp l)
  intro c
  apply Classical.byContradiction
  intro z
  exact c (fun w p => ⟨window_test hm d a b (.shiftBy p .base) z,
    window_test hm d a b (.shiftBy p .close) z⟩)

namespace Examples
variable {P : Bool → Prop}

theorem no_other_letter (h : ∀ a, P a → a = A) {x : Obj Bool} (f : 0 < balance x.side) :
    ¬Reach first P x := by
  rintro ⟨w,v,g⟩
  exact positive_blocked f ⟨w,fun a p => h a (v a p),g⟩

theorem price_extra (hm : 2 ≤ m) (h : ∀ a, P a → a=A) :
    Separates first m P k t (atLevel m (by omega) [A]) (atLevel m (by omega) [A,A]) ↔
      m+3 ≤ k ∧ m+3 ≤ 2^t := by
  let x := atLevel m (by omega) [A]
  let y := atLevel m (by omega) [A,A]
  constructor
  · rintro ⟨q,p,l,r⟩
    have a : Hidden first m P x :=
      ⟨Nat.le_refl _,fun _ => no_other_letter h (by decide : 0 < balance [A])⟩
    have b : Hidden first m P y :=
      ⟨Nat.le_refl _,fun _ => no_other_letter h (by decide : 0 < balance [A,A])⟩
    have v : ¬ min k (2^t) ≤ m+2 := fun z =>
      r ((hidden_tie (by omega) (tighten p) z a b).mp l)
    omega
  rintro ⟨c,d⟩
  obtain ⟨q,p,f⟩ := realize_gen (P:=P) (M:=first) hm d .close
  refine ⟨q,.raise p c (Nat.le_refl _),(f x rfl).mpr ⟨[A],by decide,same_word _⟩,?_⟩
  intro z
  obtain ⟨w,l,e⟩ := (f y rfl).mp z
  have u := preserved e
  change balance w = 2 at u
  have := List.count_le_length (a:=A) (l:=w)
  unfold balance at u
  omega

end Examples
end Observations
