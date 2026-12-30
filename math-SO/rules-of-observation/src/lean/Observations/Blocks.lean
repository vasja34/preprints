import Observations.Questions
import Observations.Budget

/-! Test whether some representative reaches a given length using a
balanced binary decomposition. Subtract the next threshold below activation. -/
namespace Observations
variable {α : Type} {P : α → Prop} {M : Menu α} {m n t : Nat}

def atLeast {α : Type} : Nat → Nat → Query α
  | 0, _ => .top
  | t+1, n =>
    if n ≤ 1 then .top else
      .parts (atLeast t (n/2)) (atLeast t (n-n/2))

theorem halves (hn : 1 < n) (b : n ≤ 2^(t+1)) :
    0 < n/2 ∧ 0 < n-n/2 ∧ n/2 ≤ 2^t ∧ n-n/2 ≤ 2^t := by
  rw [Nat.pow_succ] at b
  omega

theorem enough (P : α → Prop) (hn : 0 < n) (b : n ≤ 2^t) :
    Allowed P n t (atLeast t n) := by
  induction t generalizing n with
  | zero =>
    have : n = 1 := by simp only [Nat.pow_zero] at b; omega
    subst n; exact .top
  | succ t ih =>
    by_cases f : n ≤ 1
    · simp only [atLeast,f,↓reduceIte]
      exact .raise .top hn (Nat.zero_le _)
    obtain ⟨p,q,g,z⟩ := halves (by omega : 1 < n) b
    simp only [atLeast,f,↓reduceIte]
    exact .raise (.parts (ih p g) (ih q z)) (by omega) (Nat.le_refl _)

theorem enough_iff (M : Menu α) (m : Nat) (hn : 0 < n) (b : n ≤ 2^t) (x : Obj α) :
    Yes M m (atLeast t n) x ↔ Long m n x := by
  induction t generalizing n x with
  | zero =>
    have h : n = 1 := by simp only [Nat.pow_zero] at b; omega
    subst n
    exact ⟨fun _ => .inr x.nonempty,fun _ => trivial⟩
  | succ t ih =>
    by_cases f : n ≤ 1
    · simp only [atLeast,f,↓reduceIte]
      exact ⟨fun _ => .inr (Nat.le_trans f x.nonempty),fun _ => trivial⟩
    obtain ⟨p,q,g,z⟩ := halves (by omega : 1 < n) b
    simp only [atLeast,f,↓reduceIte]
    have eq := parts_long p q (ih p g) (ih q z) x
    rwa [show n/2+(n-n/2) = n by omega] at eq

def block {α : Type} (i : Nat) : Query α :=
  .both (atLeast (i.log2+1) i) (.neg (atLeast (i.log2+1) (i+1)))

theorem block_budget (P : α → Prop) (hn : 0 < n) (b : slots n ≤ 2^t) :
    Allowed P (n+1) t (block n) := by
  have d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b
  have f := slots_big n
  exact .raise (.both (.raise (enough P hn (Nat.le_trans (Nat.le_succ n) f))
    (Nat.le_succ _) (Nat.le_refl _)) (.neg (enough P (Nat.succ_pos _) f))) (Nat.le_refl _) d

theorem block_read (M : Menu α) (hn : 0 < n) (sm : n < m) (x : Obj α) :
    Yes M m (block n) x ↔ Spells M m n x := by
  have f := slots_big n
  simp only [block,Yes,enough_iff M m hn (Nat.le_trans (Nat.le_succ n) f),
    enough_iff M m (Nat.succ_pos n) f]
  constructor
  · rintro ⟨l,h⟩
    have a : size x = n := by unfold Long at *; omega
    exact ⟨x,same_refl _,a⟩
  · rintro ⟨z,e,r⟩
    have l := e.1
    have p : z.level < m := by unfold size at r; omega
    have y := same_size e p
    unfold Long
    omega

end Observations
