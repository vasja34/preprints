import Observations.Rematching

/-! Realize the adjusted coordinates by genuine nonempty pieces.
At activation the target's pair count can be chosen freely. -/
namespace Observations.Examples

variable {m : Nat} {k a p : Int} {x y : Obj Bool}

def displayWord (a p : Int) := List.replicate (p + max a 0).toNat A ++
    List.replicate (p + max (-a) 0).toNat B

theorem word_exact (a : Int) (h : 0 ≤ p) :
    balance (displayWord a p) = a ∧ pairs (displayWord a p) = p := by
  simp [balance,pairs,displayWord,List.count_append,List.count_replicate,A,B]
  omega

theorem rebuild (m : Nat) (hk : 0 < k) (g : Ends k (balance x.side) a)
    (f : Cap k (pairs x.side) p) (hp : 0 ≤ p) :
    ∃ y, Close m k x y ∧ balance y.side = a ∧ pairs y.side = p := by
  obtain ⟨d,i⟩ := word_exact a hp
  have h : 0 < x.level + (displayWord a p).length := by
    apply Classical.byContradiction
    intro h0
    have r : displayWord a p = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [r,show balance [] = 0 by rfl] at d
    rw [r,show pairs [] = 0 by rfl] at i
    have l := total_count x.side
    have h1 := x.nonempty
    unfold Ends balance at g
    unfold Cap pairs at f
    omega
  refine ⟨⟨x.level,displayWord a p,h⟩,⟨rfl,?_,fun _ => ?_⟩,d,i⟩
  · exact d.symm ▸ g
  · exact i.symm ▸ f

theorem close_after {z : Obj Bool} (h : Same first m x y) (e : Close m k y z) :
    Close m k x z := by
  refine ⟨h.1.trans e.1,?_,fun hx => ?_⟩
  · rw [preserved (same_state h)]
    exact e.2.1
  rw [pairs_perm ((low_iff hx).mp h).2]
  exact e.2.2 (h.1 ▸ hx)

theorem match_join {u v : Obj Bool} (hk : 0 < k)
    (e : Close m (3*k) (plus u v) y) :
    ∃ a b, Same first m (plus a b) y ∧ Close m k u a ∧ Close m k v b := by
  have g := e.2.1
  simp only [plus,balance_add] at g
  let q := if (plus u v).level < m then pairs y.side else pairs (plus u v).side
  have f : Cap (3*k) (pairs (plus u v).side) q := by
    unfold q
    split
    · exact e.2.2 ‹_›
    · exact .inl rfl
  simp only [plus,join_pairs] at f
  obtain ⟨s,t,i,l,xs,yt,ui,vl,hi,hl,eq,c⟩ :=
    rematch hk (pairs_pos u.side) (pairs_pos v.side) g f
  obtain ⟨a,ua,sa,ia⟩ := rebuild m hk xs ui hi
  obtain ⟨b,vb,tb,lb⟩ := rebuild m hk yt vl hl
  have d : (plus a b).level = (plus u v).level := by
    simp only [plus,ua.1,vb.1]
  have j : balance (plus a b).side = balance y.side := by
    simp only [plus,balance_add,sa,tb,eq]
  refine ⟨a,b,?_,ua,vb⟩
  by_cases p : (plus u v).level < m
  · apply (low_iff (d ▸ p : (plus a b).level < m)).mpr
    refine ⟨d.trans e.1, coord_perm j ?_⟩
    simp only [plus,join_pairs,sa,tb,ia,lb,c]
    exact ite_eq_left p
  · exact (high_iff (by omega : m ≤ (plus a b).level)).mpr
      ⟨d.trans e.1,balance_iff.mpr j⟩

end Observations.Examples
