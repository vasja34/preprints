import Observations.Questions

/-! The same named syntax is evaluated against both menus. Early questions
must work through a length cut and, at the last step, a purity check. -/
namespace Observations

variable {α : Type} {x y z : Obj α} {m k t : Nat} {M N : Menu α}

def Near (m k : Nat) (x y : Obj α) :=
  (Long m k x ∧ Long m k y) ∨
  (x.level < m ∧ y.level < m ∧ size x = size y ∧
    (k ≤ m ∨ (x.side = [] ↔ y.side = [])))

theorem near_swap (r : Near m k x y) : Near m k y x := by
  rcases r with ⟨a,b⟩|⟨a,b,c,d⟩
  · exact .inl ⟨b,a⟩
  · exact .inr ⟨b,a,c.symm,d.imp_right Iff.symm⟩

theorem long_down {j : Nat} (h : Long m k x) (l : j ≤ k) : Long m j x :=
  h.imp_right (Nat.le_trans l)

theorem near_less {j : Nat} (r : Near m k x y) (l : j ≤ k) : Near m j x y := by
  rcases r with ⟨a,b⟩|⟨a,b,c,d⟩
  · exact .inl ⟨long_down a l,long_down b l⟩
  · exact .inr ⟨a,b,c,d.imp_left (Nat.le_trans l)⟩

theorem near_size (h : k ≤ m) (e : size x = size y) : Near m k x y := by
  by_cases b : k ≤ size x
  · exact .inl ⟨.inr b,.inr (e ▸ b)⟩
  · unfold size at e b
    exact .inr ⟨by omega,by omega,e,.inl h⟩

theorem long_shift (h : Long m k x) (d : Nat) (w : List α) :
    Long m k (shift x d w) := by
  rcases h with h|h
  · exact .inl (by dsimp [shift]; omega)
  · exact .inr (by rw [shift_size]; omega)

theorem near_move (b : k ≤ m+1) (r : Near m k x y) (d : Nat) (w : List α) :
    Near m k (shift x d w) (shift y d w) := by
  rcases r with ⟨l,h⟩|⟨_,_,len,pure⟩
  · exact .inl ⟨long_shift l _ _,long_shift h _ _⟩
  have e : size (shift x d w) = size (shift y d w) := by
    rw [shift_size,shift_size,len]
  by_cases small : k ≤ m
  · exact near_size small e
  by_cases z : k ≤ size (shift x d w)
  · exact .inl ⟨.inr z,.inr (e ▸ z)⟩
  have eq : (shift x d w).side = [] ↔ (shift y d w).side = [] := by
    simp only [shift,List.append_eq_nil_iff,pure.resolve_left small]
  have l' : (shift x d w).side.length = 0 ↔ (shift y d w).side.length = 0 := by
    simpa only [List.length_eq_zero_iff] using eq
  unfold size at e z
  by_cases h : m ≤ (shift x d w).level
  · exact .inl ⟨.inl h,.inl (by omega)⟩
  exact .inr ⟨by omega,by omega,e,.inr eq⟩

theorem exact_cut {i j : Nat} (hi : 0 < i) (hj : 0 < j)
    (h : Spells M m (i+j) x) :
    ∃ a b, Same M m (plus a b) x ∧ size a = i ∧ size b = j := by
  obtain ⟨z,e,l⟩ := h
  obtain ⟨a,b,h',f,g⟩ := literal_cut hi hj l
  exact ⟨a,b,h' ▸ e,f,g⟩

theorem fill_tail {i j : Nat} (hi : 0 < i) (hj : 0 < j)
    (h : Long m (i+j) x) :
    ∃ a b, Same M m (plus a b) x ∧ size a = i ∧ j ≤ size b := by
  obtain ⟨z,e,f⟩ := (has_length (M:=M)).mp h
  obtain ⟨a,b,l,s,u⟩ := literal_cut (x:=z) hi (by omega : 0 < size z-i) (by omega)
  rw [← l] at e
  exact ⟨a,b,e,s,by omega⟩

theorem long_adapter {i j : Nat} {a b : Obj α}
    (hj : j ≤ m) (pi : 0 < i) (pj : 0 < j)
    (ta : i ≤ size a)
    (len : Long m (i + min j (size b)) y) :
    ∃ u v, Same N m (plus u v) y ∧ Near m i a u ∧ Near m j b v := by
  have pb := b.nonempty
  change 0 < size b at pb
  have f : Long m (min j (size b) + i) y := by rw [Nat.add_comm]; exact len
  obtain ⟨v,u,e,l,r⟩ := fill_tail (M:=N) (by omega : 0 < min j (size b)) pi f
  refine ⟨u,v,same_trans (swap_parts _ _) e,.inl ⟨.inr ta,.inr r⟩,?_⟩
  by_cases h : j ≤ size b
  · exact .inl ⟨.inr h,.inr (by omega)⟩
  · exact near_size hj (by omega)

theorem match_short_parts {i j : Nat} {a b : Obj α}
    (hi : i ≤ m) (hj : j ≤ m) (pi : 0 < i) (pj : 0 < j)
    (len : ∀ n ≤ i+j, Long m n x → Long m n y)
    (short : ∀ n, n+2 ≤ i+j → Spells M m n x → Spells N m n y)
    (e : Same M m (plus a b) x) :
    ∃ u v, Same N m (plus u v) y ∧ Near m i a u ∧ Near m j b v := by
  have f : Long m (size a + size b) x :=
    (has_length (M:=M)).mpr ⟨_,e,Nat.le_of_eq (plus_size a b).symm⟩
  by_cases la : i ≤ size a
  · exact long_adapter hj pi pj la (len _ (by omega) (long_down f (by omega)))
  by_cases lb : j ≤ size b
  · obtain ⟨v,u,p,r,s⟩ := long_adapter (N:=N) (b:=a) hi pj pi lb
      (len _ (by omega) (long_down f (by omega)))
    exact ⟨u,v,same_trans (swap_parts _ _) p,s,r⟩
  have pa : 0 < size a := a.nonempty
  have pb : 0 < size b := b.nonempty
  obtain ⟨u,v,g,h,h'⟩ := exact_cut pa pb
    (short _ (by omega) ⟨_,e,plus_size a b⟩)
  exact ⟨u,v,g,near_size hi h.symm,near_size hj h'.symm⟩

theorem short_spelling {n : Nat} (h : Spells M m n x) (hn : n < m) :
    x.level < m ∧ size x = n := by
  obtain ⟨z,e,l⟩ := h
  have f := e.1
  have g : z.level < m := by unfold size at l; omega
  exact ⟨by omega,(same_size e g).symm.trans l⟩

theorem match_early {i j : Nat} {a b : Obj α} (pi : 0 < i) (pj : 0 < j)
    (bnd : i+j ≤ m+1) (d : Near m (i+j) x y) (e : Same M m (plus a b) x) :
    ∃ u v, Same N m (plus u v) y ∧ Near m i a u ∧ Near m j b v := by
  refine match_short_parts (by omega) (by omega) pi pj ?_ ?_ e
  · intro n le hx
    rcases d with ⟨_,l⟩|⟨a,_,l,_⟩
    · exact long_down l le
    · unfold Long at *
      omega
  · intro n le s
    obtain ⟨low,l⟩ := short_spelling s (by omega)
    rcases d with ⟨p,_⟩|⟨_,_,sz,_⟩
    · unfold Long at p
      omega
    · exact ⟨y,same_refl y,sz.symm.trans l⟩

theorem early {P : α → Prop} {q : Query α} (h : Allowed P k t q) (b : k ≤ m+1)
    (r : Near m k x y) : Yes M m q x ↔ Yes N m q y := by
  induction h generalizing x y M N with
  | top => exact Iff.rfl
  | neg _ ih => exact not_congr (ih b r)
  | both _ _ i j => exact and_congr (i b r) (j b r)
  | move d w _ _ i => exact i b (near_move b r d w)
  | raise _ l _ i => exact i (by omega) (near_less r l)
  | parts p q i j =>
    have a := leaf_positive p
    have c := leaf_positive q
    constructor
    · rintro ⟨u,v,e,l,s⟩
      obtain ⟨u',v',f,r',z⟩ := match_early (N:=N) a c b r e
      exact ⟨u',v',f,(i (by omega) r').mp l,(j (by omega) z).mp s⟩
    · rintro ⟨u,v,e,l,s⟩
      obtain ⟨u',v',f,r',z⟩ := match_early (N:=M) a c b (near_swap r) e
      exact ⟨u',v',f,(i (by omega) r').mp l,(j (by omega) z).mp s⟩

theorem before_threshold {P : α → Prop} {q : Query α} (h : Allowed P k t q)
    (b : k ≤ m+1) (x : Obj α) : Yes M m q x ↔ Yes N m q x := by
  by_cases g : m ≤ x.level
  · exact early h b (.inl ⟨.inl g,.inl g⟩)
  · exact early h b (.inr ⟨by omega,by omega,rfl,.inr Iff.rfl⟩)

end Observations
