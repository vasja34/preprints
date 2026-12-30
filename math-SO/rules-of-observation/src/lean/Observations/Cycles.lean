import Observations.Periods

/-! Positive indices start at one. The relation is uniform equality on
a chosen orbit, which can itself be an orbit in a function space. -/
namespace Observations.Cycles

def Pattern (p r a b : Nat) := a = b ∨ p ≤ a ∧ p ≤ b ∧ a % r = b % r

def Advances (R : Nat → Nat → Prop) :=
  ∀ a b, 0 < a → 0 < b → R a b → ∀ n, R (a+n) (b+n)

variable {p r a b : Nat} {R : Nat → Nat → Prop}

theorem pattern_swap (h : Pattern p r a b) : Pattern p r b a :=
  h.elim (fun f => .inl f.symm) (fun g => .inr ⟨g.2.1,g.1,g.2.2.symm⟩)

theorem circuit (e : Equivalence R) (s : Advances R) (hp : 0 < p)
    (h : R p (p+r)) (ha : p ≤ a) (n : Nat) : R a (a+n*r) := by
  induction n with
  | zero => simpa using e.refl a
  | succ n i =>
    have f := s _ _ hp (by omega) h (a+n*r-p)
    rw [Nat.succ_mul]
    exact e.trans i (by
      rw [show p+(a+n*r-p) = a+n*r by omega,show p+r+(a+n*r-p) = a+(n*r+r) by omega] at f
      exact f)

theorem suffices_pattern (e : Equivalence R) (s : Advances R) (hp : 0 < p)
    (h : R p (p+r)) (v : Pattern p r a b) : R a b := by
  rcases v with rfl|⟨l,g,t⟩
  · exact e.refl _
  obtain ⟨i,j,eq⟩ := Nat.mod_eq_mod_iff.mp t
  have a' := circuit e s hp h l i
  rw [eq] at a'
  exact e.trans a' (e.symm (circuit e s hp h g j))

def Loop (R : Nat → Nat → Prop) (p r : Nat) := 0 < r ∧ R p (p+r)

theorem minimal_gap (e : Equivalence R) (s : Advances R) (hp : 0 < p)
    (h : Loop R p r) (small : ∀ d, Loop R p d → r ≤ d)
    (ha : 0 < a) (l : a < b) (g : R a b) : a % r = b % r := by
  have big := Nat.mul_le_mul_left a h.1
  rw [Nat.mul_one] at big
  have w := s _ _ ha (by omega) g (p+a*r-a)
  rw [show a+(p+a*r-a) = p+a*r by omega,
      show b+(p+a*r-a) = p+(b-a)+a*r by omega] at w
  have t := e.trans (circuit e s hp h.2 (Nat.le_refl _) a)
    (e.trans w (e.symm (circuit e s hp h.2 (by omega : p ≤ p+(b-a)) a)))
  have z := suffices_pattern e s hp h.2 (a:=p+(b-a)) (b:=p+(b-a)%r) (.inr
    ⟨by omega,by omega,(Nat.add_mod_mod _ _ _).symm⟩)
  have q : (b-a)%r = 0 := by
    by_cases f : (b-a)%r = 0
    · exact f
    have := small _ ⟨(by omega : 0 < (b-a)%r),e.trans t z⟩
    have := Nat.mod_lt (b-a) h.1
    omega
  exact Nat.mod_eq_mod_iff.mpr ⟨(b-a)/r,0,by
    have := Nat.mod_add_div (b-a) r
    rw [Nat.mul_comm ((b-a)/r),Nat.zero_mul]; omega⟩

def Starts (R : Nat → Nat → Prop) (p : Nat) := 0 < p ∧ ∃ r, Loop R p r

theorem starts_here (ha : 0 < a) (l : a < b) (g : R a b) : Starts R a :=
  ⟨ha,b-a,by omega,by rwa [Nat.add_sub_of_le (by omega)]⟩

theorem classification (e : Equivalence R) (s : Advances R)
    (repeatAt : ∃ a b, 0 < a ∧ a < b ∧ R a b) :
    ∃ p r, 0 < p ∧ 0 < r ∧ ∀ a b, 0 < a → 0 < b → (R a b ↔ Pattern p r a b) := by
  obtain ⟨a,b,ha,l,g⟩ := repeatAt
  obtain ⟨p,⟨hp,loop⟩,small⟩ := least_witness (P:=Starts R) ⟨a,starts_here ha l g⟩
  obtain ⟨r,f,rmin⟩ := least_witness loop
  have less (x y : Nat) (x0 : 0 < x) (b : x < y) (h : R x y) : Pattern p r x y := by
    have a := small x (starts_here x0 b h)
    exact .inr ⟨a,by omega,minimal_gap e s hp f rmin x0 b h⟩
  refine ⟨p,r,hp,f.1,fun x y x0 y0 => ⟨fun h => ?_,suffices_pattern e s hp f.2⟩⟩
  by_cases lt : x < y
  · exact less x y x0 lt h
  by_cases gt : y < x
  · exact pattern_swap (less y x y0 gt (e.symm h))
  exact .inl (by omega)

variable {U : Type} (op : U → U → U)

/-- The dummy value at zero is outside every comparison. -/
def repeatAt : Nat → U → U
  | 0, x => x
  | k+1, x => if k = 0 then x else op (repeatAt k x) x

theorem unary (collision : ∃ a b, 0 < a ∧ a < b ∧ repeatAt op a = repeatAt op b) :
    ∃ p r, 0 < p ∧ 0 < r ∧ ∀ a b, 0 < a → 0 < b →
      (repeatAt op a = repeatAt op b ↔ Pattern p r a b) := by
  apply classification (R:=fun i j => repeatAt op i = repeatAt op j)
    ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ _ collision
  intro a b ha hb h n
  induction n with
  | zero => exact h
  | succ n ih =>
    funext x
    change repeatAt op ((a+n)+1) x = repeatAt op ((b+n)+1) x
    simp only [repeatAt,Nat.ne_of_gt (by omega : 0 < a+n),
      Nat.ne_of_gt (by omega : 0 < b+n),↓reduceIte,ih]

theorem pattern_sum (h : Pattern p r a b) (n : Nat) : Pattern p r (a+n) (b+n) := by
  rcases h with rfl|⟨u,v,e⟩
  · exact .inl rfl
  exact .inr ⟨by omega,by omega,by rw [Nat.add_mod,Nat.add_mod b,e]⟩

theorem pattern_scale (h : Pattern p r a b) (n : Nat) : Pattern p r (a*n) (b*n) := by
  rcases h with rfl|⟨u,v,e⟩
  · exact .inl rfl
  by_cases g : 0 < n
  · have := Nat.mul_le_mul_left a g
    have := Nat.mul_le_mul_left b g
    simp only [Nat.mul_one] at *
    exact .inr ⟨by omega,by omega,by rw [Nat.mul_mod,Nat.mul_mod b,e]⟩
  exact .inl (by rw [show n=0 by omega]; simp)

end Observations.Cycles
