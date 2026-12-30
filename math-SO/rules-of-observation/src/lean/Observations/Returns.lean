import Observations.Expansion

/-! The regular action on one active level, described directly by
optional additions and words in the letters of the side alphabet. -/
namespace Observations
variable {α : Type} {M : Menu α} {m c : Nat} {x y : Obj α}

def CanAdd (M : Menu α) (m : Nat) (x y : Obj α) :=
  ∃ d w, Same M m (shift x d w) y

def FixLevel (M : Menu α) (m c d : Nat) (u : List α) :=
  ∀ x, x.level = c → ∃ y, y.level = c ∧ Same M m (shift x d u) y

theorem add_exact (h : m ≤ x.level) : CanAdd M m x y ↔ x.level ≤ y.level := by
  constructor
  · rintro ⟨d,w,e⟩
    have v : x.level+d = y.level := e.1
    omega
  intro p
  obtain ⟨w,_,e⟩ := complement M x.side y.side
  have d : (shift x (y.level-x.level) w).level = y.level := by dsimp [shift]; omega
  exact ⟨_,w,(high_iff (by omega : m ≤ (shift x (y.level-x.level) w).level)).mpr ⟨d,e⟩⟩

theorem mutual_add (h : m ≤ x.level) :
    CanAdd M m x y ∧ CanAdd M m y x ↔ x.level = y.level := by
  constructor
  · rintro ⟨p,q⟩
    have l := (add_exact h).mp p
    have := (add_exact (by omega : m ≤ y.level)).mp q
    omega
  intro e
  exact ⟨(add_exact h).mpr (by omega),(add_exact (by omega)).mpr (by omega)⟩

theorem stabilizer (M : Menu α) (m : Nat) (l : 0 < c) (d : Nat) (w : List α) :
    FixLevel M m c d w ↔ d = 0 := by
  constructor
  · intro p
    obtain ⟨y,e,g⟩ := p (markers c l) rfl
    have t : c+d=y.level := g.1
    omega
  rintro rfl x e
  exact ⟨shift x 0 w,e,same_refl _⟩

theorem right_faithful (h : m ≤ x.level) (u v : List α) :
    Same M m (shift x 0 u) (shift x 0 v) ↔ State M u v := by
  constructor
  · intro e
    have s : State M (x.side++u) (x.side++v) := same_state e
    exact drop_common ((commute _ _).chain (s.chain (commute _ _)))
  exact fun e => (high_iff (x:=shift x 0 u) h).mpr ⟨rfl,before_word _ e⟩

theorem right_regular (h : m ≤ x.level) (l : x.level = y.level) :
    ∃ u : List α, ∀ v, Same M m (shift x 0 v) y ↔ State M v u := by
  obtain ⟨u,_,g⟩ := complement M x.side y.side
  have e : Same M m (shift x 0 u) y := (high_iff (x:=shift x 0 u) h).mpr ⟨l,g⟩
  refine ⟨u, fun v => ?_⟩
  rw [← right_faithful h]
  exact ⟨fun a => same_trans a (same_symm e),fun a => same_trans a e⟩

end Observations
