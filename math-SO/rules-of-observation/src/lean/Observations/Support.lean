import Observations.Conflict

/-! One finite question at the first effective budget has finite support
on the active boundary, even in an infinite system. -/
namespace Observations
variable {α : Type} {M : Menu α} {P : α → Prop} {m k t : Nat} {q : Query α}
variable {x y : Obj α} {L : List (List α)} {u v w : List α}

def Permitted (P : α → Prop) (L : List (List α)) :=
  ∀ w ∈ L, ∀ a ∈ w, P a

def Named (M : Menu α) (L : List (List α)) (u : List α) :=
  ∃ w ∈ L, Home M (u ++ w)

def NoSide {α : Type} (_ : α) := False

theorem no_side_hidden (hx : x.level = m) (f : ¬Named M [[]] x.side) :
    Hidden M m NoSide x := by
  refine ⟨by omega,fun _ => ?_⟩
  rintro ⟨_|⟨a,w⟩,p,g⟩
  · exact f ⟨[],by simp,g⟩
  · exact p a (by simp)

theorem permitted_append {R : List (List α)} (p : Permitted P L) (b : Permitted P R) :
    Permitted P (L ++ R) :=
  fun u e => (List.mem_append.mp e).elim (p u) (b u)

theorem named_append {R : List (List α)} :
    Named M (L ++ R) u ↔ Named M L u ∨ Named M R u := by
  constructor
  · rintro ⟨s,e,p⟩
    rcases List.mem_append.mp e with a|a
    · exact .inl ⟨s,a,p⟩
    · exact .inr ⟨s,a,p⟩
  · rintro (⟨s,e,p⟩|⟨s,e,p⟩)
    · exact ⟨s,List.mem_append_left _ e,p⟩
    · exact ⟨s,List.mem_append_right _ e,p⟩

theorem prefix_list (p : Permitted P L) (e : ∀ a ∈ w, P a) :
    Permitted P (L.map (w ++ ·)) := by
  intro u a
  obtain ⟨s,b,rfl⟩ := List.mem_map.mp a
  exact fun z h => (List.mem_append.mp h).elim (e z) (p s b z)

theorem prefix_hit (h : Named M L (u ++ w)) : Named M (L.map (w ++ ·)) u := by
  obtain ⟨v,p,d⟩ := h
  exact ⟨w ++ v,List.mem_map.mpr ⟨v,p,rfl⟩,by rwa [← List.append_assoc]⟩

def Support (M : Menu α) (m : Nat) (P : α → Prop) (q : Query α) :=
  ∃ L, Permitted P L ∧ ∀ x y : Obj α, x.level = m → y.level = m →
    ¬Named M L x.side → ¬Named M L y.side → (Yes M m q x ↔ Yes M m q y)

theorem supported (hm : 2 ≤ m) (p : Allowed P k t q) (b : k ≤ m+2) : Support M m P q := by
  induction p with
  | top => exact ⟨[],by simp [Permitted],fun _ _ _ _ _ _ => Iff.rfl⟩
  | neg _ i =>
    obtain ⟨s,v,a⟩ := i b
    exact ⟨s,v,fun x y l w h e => not_congr (a x y l w h e)⟩
  | both _ _ i j =>
    obtain ⟨s,v,a⟩ := i b
    obtain ⟨u,z,g⟩ := j b
    refine ⟨s ++ u,permitted_append v z,?_⟩
    intro x y l w h e
    rw [named_append] at h e
    exact and_congr (a _ _ l w (fun f => h (.inl f)) (fun f => e (.inl f)))
      (g _ _ l w (fun f => h (.inr f)) (fun f => e (.inr f)))
  | raise _ _ _ i => exact i (by omega)
  | move d w e g i =>
    by_cases h : d = 0
    · subst d
      obtain ⟨s,v,a⟩ := i b
      refine ⟨_,prefix_list v e,?_⟩
      intro x y l r f z
      exact a (shift x 0 w) (shift y 0 w) l r (fun h => f (prefix_hit h)) (fun h => z (prefix_hit h))
    refine ⟨[],by simp [Permitted],?_⟩
    intro x y l r _ _
    exact above (x:=shift x d w) (y:=shift y d w) (by omega) g b
      (by dsimp [shift]; omega) (by dsimp [shift]; omega)
  | parts p g _ _ =>
    refine ⟨[[]],by simp [Permitted],?_⟩
    intro x y l r f h
    have hx := no_side_hidden l f
    have hy := no_side_hidden r h
    exact ⟨hidden_parts (by omega) p g b hx hy,hidden_parts (by omega) p g b hy hx⟩

theorem same_point (h : Home M (u ++ w)) (g : Home M (v ++ w)) :
    State M u v := (home_test h).mp g

theorem one_point (M : Menu α) (w : List α) :
    ∃ u, ∀ v, Home M (v ++ w) ↔ State M u v := by
  obtain ⟨u,e⟩ := undo_word M w
  have f : Home M (u ++ w) := (commute u w).chain e
  exact ⟨u,fun _ => home_test f⟩

end Observations
