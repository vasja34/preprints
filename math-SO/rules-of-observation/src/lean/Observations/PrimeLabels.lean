import Observations.MatrixAction

/-! A direct algebraic witness that the subgroup order does not name
the primes. Swap their roles one factor at a time, fixing zero. -/
namespace Observations.Ideals
variable {p q x y a b : Nat}

theorem prime_split (r : Prime p) (h : p ∣ x*y) : p ∣ x ∨ p ∣ y := by
  obtain ⟨l,z,i,j,k⟩ := Nat.dvd_mul.mp h
  have t : l ∣ p := ⟨z,k.symm⟩
  rcases r.2 l t with d|d
  · rw [d,Nat.one_mul] at k
    exact .inr (k.symm ▸ j)
  · exact .inl (d ▸ i)

theorem no_cross (r : Prime p) (s : Prime q) (d : p ≠ q) : ¬p ∣ q :=
  fun h => (s.2 p h).elim (by have := r.1; omega) d

inductive Switch (p q : Nat) : Nat → Nat → Prop where
  | zero : Switch p q 0 0
  | still {z} : ¬p ∣ z → ¬q ∣ z → Switch p q z z
  | first {s t} : Switch p q s t → Switch p q (p*s) (q*t)
  | second {s t} : Switch p q s t → Switch p q (q*s) (p*t)

theorem flip_names (h : Switch p q x y) : Switch q p x y := by
  induction h with
  | zero => exact .zero
  | still i j => exact .still j i
  | first _ ih => exact .second ih
  | second _ ih => exact .first ih

theorem switch_back (h : Switch p q x y) : Switch p q y x := by
  induction h with
  | zero => exact .zero
  | still i j => exact .still i j
  | first _ ih => exact .second ih
  | second _ ih => exact .first ih

theorem switch_all (r : Prime p) (s : Prime q) (x : Nat) : ∃ y, Switch p q x y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x = 0
    · subst x; exact ⟨0,.zero⟩
    by_cases i : p ∣ x
    · obtain ⟨u,rfl⟩ := i
      have l : 0 < u := Nat.pos_of_ne_zero (fun h => z (by rw [h,Nat.mul_zero]))
      have f : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right r.1 l
      obtain ⟨v,w⟩ := ih u f
      exact ⟨_,.first w⟩
    by_cases j : q ∣ x
    · obtain ⟨u,rfl⟩ := j
      have l : 0 < u := Nat.pos_of_ne_zero (fun h => z (by rw [h,Nat.mul_zero]))
      have f : u < q*u := by simpa using Nat.mul_lt_mul_of_pos_right s.1 l
      obtain ⟨v,w⟩ := ih u f
      exact ⟨_,.second w⟩
    exact ⟨_,.still i j⟩

theorem switch_zero (r : Prime p) (s : Prime q) (h : Switch p q x y) (z : x=0) : y=0 := by
  have h1 := r.1
  have h2 := s.1
  induction h with
  | zero => rfl
  | still => exact z
  | first _ ih | second _ ih =>
    rw [Nat.mul_eq_zero] at z ⊢
    exact .inr (ih (by omega))

theorem strip (r : Prime p) (s : Prime q) (d : p ≠ q)
    (h : Switch p q x y) (e : p ∣ x) : ∃ u v, x=p*u ∧ y=q*v ∧ Switch p q u v := by
  induction h with
  | zero => exact ⟨0,0,rfl,rfl,.zero⟩
  | still i _ => contradiction
  | first g _ => exact ⟨_,_,rfl,rfl,g⟩
  | second _ ih =>
    obtain ⟨u,v,z,j,l⟩ := ih ((prime_split r e).resolve_left (no_cross r s d))
    exact ⟨q*u,p*v,by rw [z,Nat.mul_left_comm],by rw [j,Nat.mul_left_comm],.second l⟩

theorem switch_unique (r : Prime p) (s : Prime q) (d : p ≠ q)
    (h : Switch p q x y) (f : Switch p q x b) : y=b := by
  induction h generalizing b with
  | zero => exact (switch_zero r s f rfl).symm
  | still i j =>
    cases f with
    | zero | still => rfl
    | first => exact False.elim (i (Nat.dvd_mul_right _ _))
    | second => exact False.elim (j (Nat.dvd_mul_right _ _))
  | @first x y _ ih =>
    obtain ⟨u,v,e,z,g⟩ := strip r s d f (Nat.dvd_mul_right _ _)
    have := Nat.eq_of_mul_eq_mul_left (by have := r.1; omega : 0 < p) e
    subst u
    rw [ih g,z]
  | @second x y _ ih =>
    obtain ⟨u,v,e,z,g⟩ := strip s r d.symm (flip_names f) (Nat.dvd_mul_right _ _)
    have := Nat.eq_of_mul_eq_mul_left (by have := s.1; omega : 0 < q) e
    subst u
    rw [ih (flip_names g),z]

theorem switch_mul (r : Prime p) (s : Prime q) (h : Switch p q x y)
    (g : Switch p q a b) : Switch p q (x*a) (y*b) := by
  induction h with
  | zero => simpa using (Switch.zero (p:=p) (q:=q))
  | first _ i => rw [Nat.mul_assoc,Nat.mul_assoc q]; exact .first i
  | second _ i => rw [Nat.mul_assoc,Nat.mul_assoc p]; exact .second i
  | @still z u v =>
    induction g with
    | zero => simpa using (Switch.zero (p:=p) (q:=q))
    | still i j =>
      exact .still (fun h => (prime_split r h).elim u i) (fun h => (prime_split s h).elim v j)
    | first _ i => rw [Nat.mul_left_comm z p,Nat.mul_left_comm z q]; exact .first i
    | second _ i => rw [Nat.mul_left_comm z q,Nat.mul_left_comm z p]; exact .second i

theorem prime_exchange (r : Prime p) (s : Prime q) (d : p ≠ q) :
    ∃ f : Nat → Nat, f 0 = 0 ∧ f 1 = 1 ∧ f p = q ∧ f q = p ∧ (∀ n, f (f n) = n) ∧
      (∀ a b, f a ∣ f b ↔ a ∣ b) ∧ ¬(∀ a b, f (a+b) = f a + f b) := by
  let f := fun n => Classical.choose (switch_all r s n)
  have spec (n) : Switch p q n (f n) := Classical.choose_spec (switch_all r s n)
  have val (n z) : Switch p q n z → f n = z := switch_unique r s d (spec n)
  have a : Switch p q 1 1 := .still
    (fun g => by have := Nat.le_of_dvd (by decide) g; have := r.1; omega)
    (fun g => by have := Nat.le_of_dvd (by decide) g; have := s.1; omega)
  have hp : f p = q := val _ _ (by simpa using a.first)
  have hz := val 0 0 .zero
  have ho := val _ _ a
  have rev (n) : f (f n) = n := val _ _ (switch_back (spec n))
  have tr {i j} (l : i ∣ j) : f i ∣ f j := by
    obtain ⟨k,rfl⟩ := l
    exact ⟨f k,val _ _ (switch_mul r s (spec i) (spec k))⟩
  refine ⟨f,hz,ho,hp,val _ _ (by simpa using a.second),rev,fun i j => ?_,?_⟩
  · exact ⟨fun l => by simpa only [rev] using tr l,tr⟩
  intro h
  have g (n : Nat) : f n = n := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [h,ih,ho]
  exact d ((g p).symm.trans hp)

end Observations.Ideals
