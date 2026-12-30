import Observations.Interpolation

/-! Every finite parity request at this budget succeeds on the first
menu. One question answering it on the entire level is impossible. -/
namespace Observations.Examples

def EvenSide (u : List Bool) := u.length % 2 = 0

theorem also_second {u v : List Bool} (h : State first u v) : State second u v := by
  induction h with
  | order e => exact .order e
  | packet p => exact .packet (by simp [first] at p; simp [second,p])
  | back _ i => exact i.back
  | chain _ _ i j => exact i.chain j
  | extra _ _ i => exact i.extra _

theorem local_parity (yes no : List (List Bool))
    (l : ∀ u ∈ yes, EvenSide u) (r : ∀ v ∈ no, ¬EvenSide v) :
    FitsSigns first 2 AnySide 4 2 (yes.map pair) (no.map pair) := by
  rw [interpolate (by decide)]
  intro x a y b
  obtain ⟨u,w,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,z,rfl⟩ := List.mem_map.mp b
  have u0 : u.length % 2 = 0 := l u w
  have e : ¬State first u v := fun h => r v z ((parity_kept (also_second h)).symm.trans u0)
  exact (threshold_price (by decide : 2 ≤ 2) rfl rfl e).mpr (by decide)

theorem length_cap (L : List (List Bool)) : ∃ n, ∀ w ∈ L, w.length ≤ n := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons u L i =>
    obtain ⟨n,g⟩ := i
    refine ⟨max n u.length,?_⟩
    intro w b
    rcases List.mem_cons.mp b with rfl|e
    · omega
    have := g w e; omega

theorem past (L : List (List Bool)) : ∃ n, ∀ d, n < d → ¬ Named first L (List.replicate d A) := by
  obtain ⟨n,f⟩ := length_cap L
  refine ⟨n,?_⟩
  rintro d b ⟨w,g,e⟩
  have z := preserved e
  have eq : balance (List.replicate d A) = (d : Int) := by
    simp [balance,List.count_replicate,A,B]
  rw [balance_add,eq,show balance [] = 0 by rfl] at z
  have := f w g
  have := List.count_le_length (l:=w) (a:=B)
  unfold balance at z
  omega

theorem parity_fails (t : Nat) : ¬Recognizes first 2 AnySide t EvenSide := by
  intro e
  obtain ⟨L,_,f⟩ := off_list (by decide : 2 ≤ 2) e
  obtain ⟨n,b⟩ := past L
  have g := f _ _ (b (2*n+2) (by omega)) (b (2*n+3) (by omega))
  simp only [EvenSide,List.length_replicate] at g
  omega

end Observations.Examples
