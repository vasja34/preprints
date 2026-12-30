import Observations.Definable
import Observations.Examples

/-! Finite panels and the extra leaf. A hidden factor may use side letters
unavailable as additions. -/
namespace Observations
variable {α : Type} {M : Menu α} {P : α → Prop} {m t : Nat}
variable {L : List (List α)} {x : Obj α} {qs : List (Query α)}

theorem battery (hm : 2 ≤ m) (p : ∀ q ∈ qs, ∃ t, Allowed P (m+2) t q) (M : Menu α) :
    ∃ L, Permitted P L ∧ ∀ x y : Obj α, x.level = m → y.level = m →
    ¬Named M L x.side → ¬Named M L y.side →
    ∀ q ∈ qs, Yes M m q x ↔ Yes M m q y := by
  induction qs with
  | nil => exact ⟨[],by simp [Permitted],by simp⟩
  | cons q qs ih =>
    obtain ⟨t,a⟩ := p q (by simp)
    obtain ⟨L,f,g⟩ := supported (M:=M) hm a (Nat.le_refl _)
    obtain ⟨R,b,d⟩ := ih (fun r e => p r (by simp [e]))
    refine ⟨L ++ R,permitted_append f b,?_⟩
    intro x y l r v w u e
    rw [named_append] at v w
    rcases List.mem_cons.mp e with rfl|z
    · exact g _ _ l r (fun h => v (.inl h)) (fun h => w (.inl h))
    exact d _ _ l r (fun h => v (.inr h)) (fun h => w (.inr h)) u z

def oneExtra {α : Type} (m t : Nat) : Query α :=
  .parts (block 1) (.neg (atLeast t (m+1)))

theorem extra_cost (hm : 2 ≤ m) (d : m+1 ≤ 2^t) (P : α → Prop) :
    Allowed P (m+3) (t+1) (oneExtra m t) := by
  have b : slots 1 ≤ 2^t := (slots_le (by decide : 0 < 1)).mpr (by omega)
  have h := Allowed.parts (block_budget P (by decide : 0 < 1) b)
    (.neg (enough P (by omega : 0 < m+1) d))
  exact .raise h (by omega) (Nat.le_refl _)

theorem extra_read (hm : 2 ≤ m) (d : m+1 ≤ 2^t) (g : x.level = m) :
    Yes M m (oneExtra m t) x ↔ ∃ w, w.length ≤ 1 ∧ State M w x.side := by
  constructor
  · rintro ⟨u,v,e,a,b⟩
    obtain ⟨l,h⟩ := short_spelling
      ((block_read M (by decide : 0 < 1) (by omega : 1 < m) u).mp a) (by omega)
    have f : ¬Long m (m+1) v := fun p => b ((enough_iff M m (by omega) d v).mpr p)
    have z : u.level + v.level = x.level := e.1
    refine ⟨u.side ++ v.side,?_,same_state e⟩
    rw [List.length_append]
    unfold Long size at f
    unfold size at h
    omega
  rintro ⟨w,b,e⟩
  let u : Obj α := markers 1 (by decide)
  let v := atLevel (m-1) (by omega) w
  refine ⟨u,v,(high_iff ?_).mpr ⟨?_,e⟩,
    (block_read M (by decide : 0 < 1) (by omega) u).mpr ⟨u,same_refl _,rfl⟩,?_⟩
  · dsimp [plus,v,u,markers,atLevel]; omega
  · dsimp [plus,v,u,markers,atLevel]; omega
  · intro r
    have := (enough_iff M m (by omega) d v).mp r
    simp only [Long,size,v,atLevel] at this
    omega

namespace Examples

theorem five_leaves :
    (¬∃ t, Separates first 2 onlyA 4 t (pair [A]) (pair [A,A])) ∧
    Separates first 2 NoSide 5 3 (pair [A]) (pair [A,A]) := by
  have d : 2+1 ≤ 2^2 := by decide
  have h := extra_read (M:=first) (by decide : 2 ≤ 2) d (x:=pair [A]) rfl
  have g := extra_read (M:=first) (by decide : 2 ≤ 2) d (x:=pair [A,A]) rfl
  refine ⟨permitted.1,_,extra_cost (by decide) d _,h.mpr ⟨[A],by decide,same_word _⟩,?_⟩
  intro z
  obtain ⟨w,b,e⟩ := g.mp z
  have u := preserved e
  change balance w = 2 at u
  have := List.count_le_length (a:=A) (l:=w)
  unfold balance at u; omega

end Examples
end Observations
