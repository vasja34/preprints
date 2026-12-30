import Observations.Columns

/-! The certificate for a type can be confined to its descendants.
Only a simultaneous inverse, on the whole table, makes this step valid. -/
namespace Observations.Tables
variable {α : Type}

inductive Down (T : Book α) : α → α → Prop where
  | root (v) : Down T v v
  | go {v u x} : u ∈ T.children v → Down T u x → Down T v x

variable {T : Book α} {v u x : α}

theorem descend (p : Down T v u) (q : Down T u x) : Down T v x := by
  induction p with
  | root => exact q
  | go e _ i => exact .go e (i q)

theorem child (p : Down T v u) (q : x ∈ T.children u) : Down T v x :=
  descend p (.go q (.root _))

theorem can_expose (h : Down T v x) : Covered (Decl T) [v] [x] := by
  induction h with
  | root => exact covers (same _)
  | go e _ ih =>
    exact cover_chain (covers (Eqw.rule rfl)) (cover_chain (extract_piece e) ih)

def Spanned (T : Book α) (v : α) (s : List α) := ∀ i ∈ s, Down T v i

theorem span_copies {s : List α} (e : Spanned T v s) (n : Nat) :
    Spanned T v (copies s n) := by
  induction n with
  | zero => simp [Spanned,copies]
  | succ n ih =>
    intro i b
    rw [copies] at b
    exact (List.mem_append.mp b).elim (e i) (ih i)

theorem span_append {s t : List α} (h : Spanned T v s) (e : Spanned T v t) :
    Spanned T v (s ++ t) := fun i p => (List.mem_append.mp p).elim (h i) (e i)

variable [DecidableEq α] {d : Nat} {w : α → Int}

theorem off_row (p : Down T v u) (g : ¬Down T v x) : row T x u = 0 := by
  have a : x ≠ u := by rintro rfl; exact g p
  have b : (T.children u).count x = 0 :=
    List.count_eq_zero.mpr (fun h => g (child p h))
  simp [row,unitAt,a,number,b]

theorem localized (h : Kills T d) (hd : 0 < d) (e : columnEq T v d w) :
    ∀ x, ¬Down T v x → w x = 0 := by
  classical
  let outside (a : α) := decide (¬Down T v a)
  let f := T.nodes.filter outside
  have who (a : α) : a ∈ f ↔ ¬Down T v a := by simp [f,outside,T.all]
  have trim (i) (b : i ∈ f) (s : α → Int) :
      dot f (row T i) s = dot T.nodes (row T i) s := by
    refine total_filter outside ?_
    intro j _ l
    have a : Down T v j := by simpa [outside] using l
    rw [off_row a ((who _).mp b),Int.zero_mul]
  have inv : ScaledInverse f f (row T) d := by
    intro j _
    obtain ⟨a,g⟩ := h j
    exact ⟨a,fun i b => by rw [trim i b,g]⟩
  have dd : f.Nodup := List.Nodup.sublist (List.filter_sublist) T.nodup
  have g : ∀ i ∈ f, dot f (row T i) w = 0 := by
    intro i a
    have l : i ≠ v := by rintro rfl; exact (who _).mp a (.root _)
    rw [trim i a,e]
    simp [unitAt,l]
  intro x c
  exact eliminate_square dd rfl (by omega) inv w g x ((who x).mpr c)

end Observations.Tables
