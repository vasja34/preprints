import Observations.Restriction

/-! Completeness of the early records, including comparisons across menus. -/
namespace Observations
variable {α : Type} {M N : Menu α} {x y : Obj α} {m k n : Nat}

def Agree (M N : Menu α) (m k : Nat) (x y : Obj α) :=
  ∀ {q : Query α} {t}, Allowed AnySide k t q → (Yes M m q x ↔ Yes N m q y)

theorem agree_swap (h : Agree M N m k x y) : Agree N M m k y x :=
  fun p => (h p).symm

theorem agree_move (h : Agree M N m k x y) (d : Nat) (w : List α) :
    Agree M N m k (shift x d w) (shift y d w) :=
  fun p => h (.move d w (fun _ _ => trivial) p)

theorem agree_long (h : Agree M N m k x y) (l : n ≤ k) : Long m n x ↔ Long m n y := by
  by_cases b : 0 < n
  · have e := Nat.le_of_lt (Nat.lt_two_pow_self (n:=n))
    exact (enough_iff M m b e x).symm.trans
      ((h (.raise (enough _ b e) l (Nat.le_refl _))).trans (enough_iff N m b e y))
  · exact ⟨fun _ => .inr (by omega),fun _ => .inr (by omega)⟩

theorem agree_sizes (h : Agree M N m k x y) (r : ¬Long m k x) :
    x.level < m ∧ y.level < m ∧ size x = size y ∧ size x < k := by
  have s := mt (agree_long h (Nat.le_refl _)).mpr r
  unfold Long at r s
  have a := agree_long h (by omega : size x ≤ k)
  have b := agree_long h (by omega : size y ≤ k)
  unfold Long at a b
  omega

theorem pure_check (l : size x ≤ m) :
    Long m (m+1) (shift x (m-size x) []) ↔ x.side = [] := by
  rw [Long,shift_size,← List.length_eq_zero_iff]
  simp only [shift,List.length_nil,size] at *
  omega

theorem early_profile (b : k ≤ m+1) : Agree M N m k x y ↔ Near m k x y := by
  refine ⟨?_,fun f {_ _} p => early p b f⟩
  intro h
  by_cases r : Long m k x
  · exact .inl ⟨r,(agree_long h (Nat.le_refl _)).mp r⟩
  obtain ⟨l,g,e,z⟩ := agree_sizes h r
  refine .inr ⟨l,g,e,?_⟩
  by_cases a : k ≤ m
  · exact .inl a
  have t := agree_long (agree_move h (m-size x) []) (by omega : m+1 ≤ k)
  rw [pure_check (by omega),e,pure_check (by omega)] at t
  exact .inr t

end Observations
