import Observations.Matched

/-! Each finite question eventually gives one fixed answer at each end of
every active level. Its computable cutoff is uniform in the marker count. -/
namespace Observations.Examples

def cutoff : Query Bool → Int
  | .top => 1
  | .neg q => cutoff q
  | .both q r => max (cutoff q) (cutoff r)
  | .move _ w q => cutoff q + w.length
  | .parts q r => 3 * max (cutoff q) (cutoff r)

theorem cutoff_pos (q : Query Bool) : 0 < cutoff q := by
  induction q <;> rw [cutoff] <;> omega

variable {m c : Nat} {q r : Query Bool} {x y : Obj Bool}

def ReadsCap (m : Nat) (q : Query Bool) :=
  ∀ ⦃x y : Obj Bool⦄, Close m (cutoff q) x y → (Yes first m q x ↔ Yes first m q y)

theorem parts_forward (i : ReadsCap m q) (j : ReadsCap m r)
    (e : Close m (cutoff (.parts q r)) x y) (a : Yes first m (.parts q r) x) :
    Yes first m (.parts q r) y := by
  obtain ⟨u,v,g,l,s⟩ := a
  rw [cutoff] at e
  have p := cutoff_pos q
  obtain ⟨b,d,h,f,t⟩ := match_join (by omega : 0 < max (cutoff q) (cutoff r))
    (close_after g e)
  exact ⟨b,d,h,(i (close_cut f (by omega))).mp l,(j (close_cut t (by omega))).mp s⟩

theorem reads_cap (m : Nat) (q : Query Bool) : ReadsCap m q := by
  induction q with
  | top => exact fun _ _ _ => Iff.rfl
  | neg q i => exact fun _ _ e => not_congr (i e)
  | both q r i j =>
    intro x y h
    rw [cutoff] at h
    exact and_congr (i (close_cut h (by omega))) (j (close_cut h (by omega)))
  | move d w q i =>
    intro x y h
    rw [cutoff] at h
    exact i (close_move (cutoff_pos q) d w h)
  | parts q r i j =>
    intro x y h
    exact ⟨parts_forward i j h,parts_forward i j (close_swap h)⟩

theorem tails (hc : m ≤ c) (q : Query Bool) (hx : x.level = c) (hy : y.level = c)
    (f : Ends (cutoff q) (balance x.side) (balance y.side)) :
    Yes first m q x ↔ Yes first m q y :=
  reads_cap _ _ ⟨hx.trans hy.symm,f,fun h => False.elim (by omega)⟩

theorem parity_unbounded (hc : m ≤ c) (hp : 0 < c) :
    ¬∃ q, ∀ u, Yes first m q (atLevel c hp u) ↔ EvenSide u := by
  rintro ⟨q,h⟩
  let a := 2 * (cutoff q).toNat
  let u := List.replicate a A
  let v := List.replicate (a+1) A
  have e : Ends (cutoff q) (balance u) (balance v) := by
    refine .inr (.inl ?_)
    simp [u,v,balance,List.count_replicate,A,B,a]
    omega
  have b := tails (x:=atLevel c hp u) (y:=atLevel c hp v) hc q rfl rfl e
  rw [h,h] at b
  simp only [EvenSide,u,v,List.length_replicate,a] at b
  omega

theorem finite_cost {α : Type} (q : Query α) : ∃ k t, Allowed AnySide k t q := by
  induction q with
  | top => exact ⟨1,0,.top⟩
  | neg q i =>
    obtain ⟨k,t,a⟩ := i
    exact ⟨k,t,.neg a⟩
  | move d w q i =>
    obtain ⟨k,t,a⟩ := i
    exact ⟨k,t,.move d w (fun _ _ => trivial) a⟩
  | both q r i j =>
    obtain ⟨k,t,a⟩ := i
    obtain ⟨l,s,b⟩ := j
    exact ⟨max k l,max t s,.both (.raise a (by omega) (by omega)) (.raise b (by omega) (by omega))⟩
  | parts q r i j =>
    obtain ⟨k,t,a⟩ := i
    obtain ⟨l,s,b⟩ := j
    exact ⟨k+l,max t s + 1,.parts (.raise a (Nat.le_refl _) (by omega))
      (.raise b (Nat.le_refl _) (by omega))⟩

end Observations.Examples
