import Observations.Buffer

/-! A second way to absorb a remainder. Strong connectivity and branching
make every nonempty word able to supply an arbitrary finite request. -/
namespace Observations.Tables
variable {α : Type} {T : Book α} {v : α} {u w z : List α}

def Connected (T : Book α) := ∀ x y, Down T x y
def Binary (T : Book α) := ∀ x, ∃ a b, T.children x = [a,b]
def UnitWord (T : Book α) (z : List α) :=
  z ≠ [] ∧ ∀ u, u ≠ [] → Eqw (Decl T) (u ++ z) u

theorem connected_cover (p : Connected T) (b : Binary T) (v : α) (w : List α) :
    ∃ r, r ≠ [] ∧ Eqw (Decl T) [v] (w ++ r) := by
  induction w generalizing v with
  | nil => exact ⟨[v],by simp,same _⟩
  | cons a w ih =>
    obtain ⟨i,j,e⟩ := b v
    obtain ⟨s,m⟩ := can_expose (p i a)
    obtain ⟨t,h,g⟩ := ih j
    have ex : Eqw (Decl T) [v] [i,j] := .rule e.symm
    exact ⟨s ++ t,by simp [h],ex.chain ((both m g).chain (middle [a] s w t))⟩

theorem arbitrary_remainder (p : Connected T) (b : Binary T) (h : u ≠ []) (w : List α) :
    ∃ r, r ≠ [] ∧ Eqw (Decl T) u (w ++ r) := by
  cases u with
  | nil => exact False.elim (h rfl)
  | cons x s =>
    obtain ⟨r,g,f⟩ := connected_cover p b x w
    exact ⟨r ++ s,by simp [g],by rw [← List.append_assoc]; exact f.extra s⟩

theorem group_words (p : Connected T) (b : Binary T) :
    ∃ z, UnitWord T z ∧ ∀ u, u ≠ [] → ∃ r, r ≠ [] ∧ Eqw (Decl T) (u ++ r) z := by
  obtain ⟨z,h,g⟩ := connected_cover p b T.first [T.first]
  refine ⟨z,⟨h,?_⟩,?_⟩
  · intro u hu
    obtain ⟨r,_,e⟩ := arbitrary_remainder p b hu [T.first]
    have step : Eqw (Decl T) ([T.first] ++ r ++ z) ([T.first] ++ r) := by
      rw [List.append_assoc]
      refine Eqw.chain (in_front [T.first] (swap r z)) ?_
      rw [← List.append_assoc]
      exact g.back.extra _
    exact (e.extra z).chain (step.chain e.back)
  intro u _
  obtain ⟨r,a,e⟩ := arbitrary_remainder p b h u
  exact ⟨r,a,e.back⟩

theorem cancel_word (p : Connected T) (b : Binary T) (hu : u ≠ []) (hw : w ≠ [])
    (e : Eqw (Decl T) (u ++ z) (w ++ z)) : Eqw (Decl T) u w := by
  by_cases f : z = []
  · simpa only [f,List.append_nil] using e
  obtain ⟨i,⟨_,g⟩,r⟩ := group_words p b
  obtain ⟨t,_,v⟩ := r z f
  have s := e.extra t
  rw [List.append_assoc,List.append_assoc] at s
  exact ((in_front u v).chain (g u hu)).back.chain (s.chain ((in_front w v).chain (g w hw)))

variable [DecidableEq α]

theorem connected_presentation (p : Connected T) (b : Binary T) (hu : u ≠ []) (hw : w ≠ []) :
    Eqw (Decl T) u w ↔ ∃ z, ∀ i, dot T.nodes (row T i) z = number u i - number w i := by
  refine ⟨certificate,?_⟩
  rintro ⟨z,g⟩
  obtain ⟨a,s,e,_,_,h⟩ := coefficients (T:=T) (v:=T.first) (w:=z)
    (fun x f => False.elim (f (p _ _))) T.nodes
  refine cancel_word p b hu hw (z:=s) (Eqw.chain (.order (List.perm_iff_count.mpr ?_))
    (in_front w e))
  intro i
  have f := h i
  rw [g] at f
  have n : number (u ++ s) i = number (w ++ a) i := by rw [number_add,number_add]; omega
  unfold number at n; omega

end Observations.Tables
