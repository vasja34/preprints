import Observations.EarlyProfile

/-! At the first successful budget, retain low levels, capped low length,
and return state. Strictly higher levels all have the same answers. -/
namespace Observations
variable {α : Type} {M : Menu α} {x y a b : Obj α} {m i j k t : Nat} {q r : Query α}

def Profile (M : Menu α) (m : Nat) (x y : Obj α) :=
  (m < x.level ∧ m < y.level) ∨
  (x.level = y.level ∧ x.level ≤ m ∧ State M x.side y.side ∧
   (x.level < m → min (size x) (m+2) = min (size y) (m+2)))

theorem profile_swap (e : Profile M m x y) : Profile M m y x := by
  rcases e with ⟨l,r⟩|⟨h,b,f,d⟩
  · exact .inl ⟨r,l⟩
  exact .inr ⟨h.symm,by omega,f.back,fun p => (d (by omega)).symm⟩

theorem profile_shift (h : Profile M m x y) (d : Nat) (w : List α) :
    Profile M m (shift x d w) (shift y d w) := by
  rcases h with ⟨a,b⟩|⟨e,l,f,g⟩
  · exact .inl ⟨by dsimp [shift]; omega,by dsimp [shift]; omega⟩
  by_cases c : x.level + d ≤ m
  · refine .inr ⟨by dsimp [shift]; omega,c,f.extra w,?_⟩
    intro low
    change x.level + d < m at low
    have := g (by omega)
    rw [shift_size,shift_size]
    omega
  exact .inl ⟨by dsimp [shift]; omega,by dsimp [shift]; omega⟩

theorem peel {n d : Nat} (hp : 0 < n) (l : n < size y) (b : d ≤ n) (u : d ≤ y.level)
    (w : n-d ≤ y.side.length) :
    ∃ v z, plus v z = y ∧ size v = n ∧ v.level = d := by
  have a : d + (y.side.take (n-d)).length = n := by rw [List.length_take]; omega
  have c : 0 < y.level-d + (y.side.drop (n-d)).length := by
    rw [List.length_drop]
    unfold size at l; omega
  let v : Obj α := ⟨d,y.side.take (n-d),by omega⟩
  let z : Obj α := ⟨y.level-d,y.side.drop (n-d),c⟩
  refine ⟨v,z,?_,a,rfl⟩
  simp only [plus,v,z,Nat.add_sub_of_le u,List.take_append_drop]

theorem low_with_spare (bd : i ≤ m+1) (p : Allowed AnySide i t q)
    (g : Allowed AnySide j t r) (one : j ≤ 1)
    (h : x.level = y.level) (l : x.level < m)
    (d : min (size x) (m+2) = min (size y) (m+2))
    (e : Same M m (plus a b) x) (s : Yes M m q a) (f : Yes M m r b) :
    Yes M m (.parts q r) y := by
  have len := same_size (same_symm e) l
  rw [plus_size] at len
  have el : a.level + b.level = x.level := e.1
  have pa : 0 < size a := a.nonempty
  have pb : 0 < size b := b.nonempty
  let n := min (size a) (m+1)
  have n0 : 0 < n := by unfold n; omega
  have n1 : n < size y := by unfold n; omega
  let c := if a.side = [] then n else min (n-1) y.level
  have g1 : c ≤ n := by unfold c; split <;> omega
  have g2 : c ≤ y.level := by
    unfold c
    split
    · rename_i z; unfold n size; rw [z,List.length_nil]; omega
    · omega
  have g3 : n - c ≤ y.side.length := by
    unfold c
    split
    · omega
    · rename_i z
      have zn := mt List.length_eq_zero_iff.mp z
      unfold size at n1 d len
      omega
  obtain ⟨v,z,ez,sz,cz⟩ := peel n0 n1 g1 g2 g3
  refine ⟨v,z,ez.symm ▸ same_refl _,(early (M:=M) p bd ?_).mp s,(one_leaf g one _ _).mp f⟩
  by_cases b' : i ≤ n
  · exact .inl ⟨.inr (by unfold n at b'; omega),.inr (by omega)⟩
  refine .inr ⟨by omega,by omega,by unfold n at *; omega,.inr ?_⟩
  rw [← List.length_eq_zero_iff (l:=v.side)]
  unfold c at cz
  unfold size at sz
  split at cz
  · exact iff_of_true (by assumption) (by omega)
  · exact iff_of_false (by assumption) (by omega)

theorem profile_parts (hm : 0 < m) (p : Allowed AnySide i t q) (g : Allowed AnySide j t r)
    (bd : i+j ≤ m+2) (h : Profile M m x y)
    (z : Yes M m (.parts q r) x) : Yes M m (.parts q r) y := by
  have pi := leaf_positive p
  have pj := leaf_positive g
  rcases h with ⟨l,f⟩|⟨e,l,f,d⟩
  · exact (above hm (.parts p g) bd l f).mp z
  by_cases high : m ≤ x.level
  · exact (respects _ ((high_iff high).mpr ⟨e,f⟩)).mp z
  have low : x.level < m := by omega
  obtain ⟨a,b,c,s,w⟩ := z
  have mxy := d low
  by_cases bi : i ≤ m
  · by_cases bj : j ≤ m
    · obtain ⟨u,v,ev,aa,bb⟩ := match_short_parts (N:=M) bi bj pi pj (x:=x) (y:=y)
        (by intros; unfold Long at *; omega) (by
          rintro n b' ⟨j',g',r'⟩
          have := same_size (same_symm g') low
          exact ⟨y,same_refl _,by omega⟩) c
      exact ⟨u,v,ev,(early p (by omega) aa).mp s,(early g (by omega) bb).mp w⟩
    · obtain ⟨u,v,h',a',b'⟩ := low_with_spare (by omega) g p (by omega) e low mxy
        (same_trans (swap_parts b a) c) w s
      exact ⟨v,u,same_trans (swap_parts v u) h',b',a'⟩
  exact low_with_spare (by omega) p g (by omega) e low mxy c s w
theorem profile_sound (hm : 0 < m) (p : Allowed AnySide k t q) (b : k ≤ m+2)
    (h : Profile M m x y) : Yes M m q x ↔ Yes M m q y := by
  induction p generalizing x y with
  | top => exact Iff.rfl
  | neg _ i => exact not_congr (i b h)
  | both _ _ i j => exact and_congr (i b h) (j b h)
  | move d w _ _ i => exact i b (profile_shift h d w)
  | raise _ _ _ i => exact i (by omega) h
  | parts u v _ _ => exact ⟨profile_parts hm u v b h,profile_parts hm u v b (profile_swap h)⟩

theorem profile_recover (hm : 2 ≤ m) (l : x.level ≤ m) (b : x.level ≤ y.level)
    (h : Agree M M m (m+2) x y) :
    x.level = y.level ∧ State M x.side y.side := by
  obtain ⟨w,u⟩ := undo_word M x.side
  let d := m-x.level
  have p := onset_plan hm
  have f : Spells M m m (shift x d w) := by
    have e : (shift x d w).level = m := by dsimp [shift,d]; omega
    have r := (at_home (M:=M) (x:=shift x d w) (by omega : 0 < m) (by omega)).mpr u
    rw [e] at r; exact r
  have s := (agree_move h d w) (compile_allowed p AnySide)
  rw [compile_read p,compile_read p] at s
  have z := s.mp f
  have eq : (shift y d w).level = m := by
    obtain ⟨a,e,g⟩ := z
    have e' : a.level = y.level + d := e.1
    unfold size at g
    unfold d at *
    dsimp [shift]; omega
  have v : Home M (y.side ++ w) :=
    (at_home (M:=M) (x:=shift y d w) (by omega : 0 < m) (by omega)).mp (by rw [eq]; exact z)
  dsimp [shift,d] at eq
  exact ⟨by omega,(home_test u).mp v⟩

theorem profile_complete (hm : 2 ≤ m) (h : Agree M M m (m+2) x y)
    (b : x.level ≤ y.level) : Profile M m x y := by
  by_cases g : x.level ≤ m
  · obtain ⟨e,f⟩ := profile_recover hm g b h
    refine .inr ⟨e,g,f,?_⟩
    intro low
    have a := agree_long h (Nat.min_le_right (size x) _)
    have u := agree_long h (Nat.min_le_right (size y) _)
    unfold Long at a u
    omega
  exact .inl ⟨by omega,by omega⟩

theorem first_profile (hm : 2 ≤ m) :
    Agree M M m (m+2) x y ↔ Profile M m x y := by
  refine ⟨?_,fun g {_ _} p => profile_sound (by omega) p (Nat.le_refl _) g⟩
  intro h
  rcases Nat.le_total x.level y.level with l|l
  · exact profile_complete hm h l
  exact profile_swap (profile_complete hm (agree_swap h) l)

end Observations
