import Observations.Price

/-! Restricted translations, arbitrary actual decompositions. Only on
activation and with depth free do we claim this first-price criterion. -/
namespace Observations
variable {α : Type} {M : Menu α} {P : α → Prop}
variable {x y a b : Obj α} {m i j k t n : Nat} {q r : Query α}

def Hidden (M : Menu α) (m : Nat) (P : α → Prop) (x : Obj α) :=
  m ≤ x.level ∧ (x.level = m → ¬ Reach M P x)

theorem hidden_move (h : Hidden M m P x) (d : Nat) {w : List α}
    (e : ∀ a ∈ w, P a) : Hidden M m P (shift x d w) := by
  obtain ⟨hi,g⟩ := h
  refine ⟨by dsimp [shift]; omega,?_⟩
  rintro eq ⟨v,l,u⟩
  change x.level + d = m at eq
  change Home M (x.side ++ w ++ v) at u
  rw [List.append_assoc] at u
  exact g (by omega) ⟨w ++ v,fun a t => (List.mem_append.mp t).elim (e a) (l a),u⟩

theorem hidden_length (h : Hidden M m P x) (l : n ≤ m) : ¬Spells M m n x := by
  rintro ⟨y,eq,g⟩
  obtain ⟨hi,f⟩ := h
  have q := eq.1
  unfold size at g
  have z := same_state (same_symm eq)
  rw [List.eq_nil_of_length_eq_zero (by omega : y.side.length = 0)] at z
  exact f (by omega) ⟨[],by simp,by simpa only [Home,List.append_nil] using z⟩

theorem smaller_representative (hm : 0 < m) (a : Obj α) :
    ∃ u : Obj α, u.level ≤ m ∧ Near m i a u := by
  by_cases h : a.level ≤ m
  · by_cases g : m ≤ a.level
    · exact ⟨a,h,.inl ⟨.inl g,.inl g⟩⟩
    exact ⟨a,h,.inr ⟨by omega,by omega,rfl,.inr Iff.rfl⟩⟩
  exact ⟨markers m hm,Nat.le_refl _,.inl ⟨.inl (by omega),.inl (Nat.le_refl _)⟩⟩

theorem long_and_free (hm : 0 < m) (one : j ≤ 1) (bd : i ≤ m+1)
    (p : Allowed P i t q) (g : Allowed P j t r) (hy : m ≤ y.level)
    (f : Yes M m q a) (l : Yes M m r b) : Yes M m (.parts q r) y := by
  obtain ⟨u,le,d⟩ := smaller_representative (i:=i) hm a
  obtain ⟨v,e⟩ := complete_factor M y u hy (Nat.le_trans le hy)
  exact ⟨u,v,e,(early p bd d).mp f,(one_leaf g one b v).mp l⟩

theorem hidden_parts {R : α → Prop} (hm : 0 < m) (p : Allowed P i t q) (g : Allowed P j t r)
    (bd : i+j ≤ m+2) (hx : Hidden M m R x) (hy : Hidden M m R y)
    (h : Yes M m (.parts q r) x) : Yes M m (.parts q r) y := by
  obtain ⟨a,b,e,l,s⟩ := h
  have pi := leaf_positive p
  have pj := leaf_positive g
  by_cases cond : i ≤ m
  · by_cases c : j ≤ m
    · obtain ⟨u,v,f,a',b'⟩ := match_short_parts (N:=M) cond c pi pj
        (fun _ _ _ => .inl hy.1) (fun _ le h => False.elim (hidden_length hx (by omega) h)) e
      exact ⟨u,v,f,(early p (by omega) a').mp l,(early g (by omega) b').mp s⟩
    · obtain ⟨u,v,f,q',r'⟩ := long_and_free hm (by omega : i ≤ 1) (by omega) g p hy.1 s l
      exact ⟨v,u,same_trans (swap_parts _ _) f,r',q'⟩
  · exact long_and_free hm (by omega) (by omega) p g hy.1 l s

theorem hidden_tie (hm : 0 < m) (p : Allowed P k t q) (bd : k ≤ m+2)
    (hx : Hidden M m P x) (hy : Hidden M m P y) : Yes M m q x ↔ Yes M m q y := by
  induction p generalizing x y with
  | top => exact Iff.rfl
  | both _ _ i j => exact and_congr (i bd hx hy) (j bd hx hy)
  | neg _ ih => exact not_congr (ih bd hx hy)
  | raise _ _ _ ih => exact ih (by omega) hx hy
  | move d w e _ ih => exact ih bd (hidden_move hx d e) (hidden_move hy d e)
  | parts a b _ _ => exact ⟨hidden_parts hm a b bd hx hy,hidden_parts hm a b bd hy hx⟩

theorem above (hm : 0 < m) (p : Allowed P k t q) (bd : k ≤ m+2)
    (hx : m < x.level) (hy : m < y.level) : Yes M m q x ↔ Yes M m q y :=
  hidden_tie hm p bd ⟨by omega,by intro; omega⟩ ⟨by omega,by intro; omega⟩

def onset (m : Nat) := Tree.fork (.leaf 1) (.leaf (m-1))

theorem onset_plan (hm : 2 ≤ m) : Plan m m (m+2) (m.log2+2) (onset m) := by
  have e := Nat.lt_log2_self (n:=m)
  have a : Plan m 1 2 (m.log2+1) (.leaf 1) := .leaf (by omega) (by omega) (by omega) (by omega)
  have b : Plan m (m-1) m (m.log2+1) (.leaf (m-1)) :=
    .leaf (by omega) (by omega) (by omega) (by omega)
  have p := Plan.fork (k:=m+2) a b (by omega)
  rw [show 1+(m-1) = m by omega] at p
  exact p

theorem one_reachable (hm : 2 ≤ m) (hx : x.level = m) (hy : y.level = m)
    (u : ¬State M x.side y.side) (h : Reach M P x) :
    Separates M m P (m+2) (m.log2+2) x y := by
  obtain ⟨w,a,b⟩ := h
  have p : Plan m x.level (m+2) (m.log2+2) (onset m) := hx.symm ▸ onset_plan hm
  exact use_tree (by omega) p (by omega) (by omega) u a b

theorem restricted (hm : 2 ≤ m) (hx : x.level = m) (hy : y.level = m)
    (u : ¬State M x.side y.side) :
    (∃ t, Separates M m P (m+2) t x y) ↔ Reach M P x ∨ Reach M P y := by
  constructor
  · rintro ⟨_,_,p,l,r⟩
    by_cases b : Reach M P x ∨ Reach M P y
    · exact b
    exact False.elim (r ((hidden_tie (by omega : 0 < m) p (Nat.le_refl _)
      ⟨by omega,fun _ z => b (.inl z)⟩ ⟨by omega,fun _ z => b (.inr z)⟩).mp l))
  · rintro (a|a)
    · exact ⟨_,one_reachable hm hx hy u a⟩
    · exact ⟨_,reverse_question (one_reachable hm hy hx (fun v => u v.back) a)⟩

theorem first_price (hm : 2 ≤ m) (hx : x.level = m) (hy : y.level = m)
    (u : ¬State M x.side y.side) :
    (∃ t, Separates M m AnySide k t x y) ↔ m+2 ≤ k := by
  constructor
  · rintro ⟨_,q,p,l,r⟩
    by_cases b : m+2 ≤ k
    · exact b
    have f : Near m k x y := .inl ⟨.inl (by omega),.inl (by omega)⟩
    exact False.elim (r ((early p (by omega) f).mp l))
  · intro le
    obtain ⟨w,a⟩ := undo_word M x.side
    obtain ⟨q,p,l,r⟩ := one_reachable (P:=AnySide) hm hx hy u ⟨w,fun _ _ => trivial,a⟩
    exact ⟨_,q,.raise p le (Nat.le_refl _),l,r⟩

end Observations
