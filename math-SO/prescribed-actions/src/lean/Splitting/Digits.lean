import Std

namespace Splitting.Digits

def value (b : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + b * value b ds

def code (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => x%b :: code b n (x/b)

theorem bounded (b n x : Nat) (hb : 0<b) :
    (code b n x).length = n ∧ ∀ d ∈ code b n x, d < b := by
  induction n generalizing x with
  | zero => simp [code]
  | succ n ih =>
    obtain ⟨e,h⟩ := ih (x/b)
    simp [code,e,Nat.mod_lt x hb]
    exact h

theorem decode (b n x : Nat) (hb : 0<b) (hx : x < b^n) :
    value b (code b n x) = x := by
  induction n generalizing x with
  | zero => simp [code,value] ; symm; simpa using hx
  | succ n ih =>
    have h : x/b < b^n := (Nat.div_lt_iff_lt_mul hb).2 (by rwa [Nat.pow_succ] at hx)
    rw [code,value,ih _ h,Nat.add_comm,Nat.div_add_mod]

theorem switch_digits (b n s : Nat) (hb : 0<b) (hs : 0<s) (h : s≤b^n)
    (current wanted : Int) :
    ∃ ds, ds.length = n ∧ (∀ d ∈ ds, d < b) ∧
      (current - (value b ds : Int) - wanted) % (s : Int) = 0 := by
  let x := (current-wanted) % (s : Int)
  have pos : (0:Int) < s := by omega
  have hx : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have hlt : x < s := Int.emod_lt_of_pos _ pos
  have hn : x.toNat < b^n := by omega
  obtain ⟨hl, hd⟩ := bounded b n x.toNat hb
  refine ⟨_, hl, hd, ?_⟩
  rw [decode b n _ hb hn,Int.toNat_of_nonneg hx]
  have he : current-x-wanted = current-wanted-x := by omega
  rw [he, Int.sub_emod]
  simp [x]

theorem count_split (a c b n : Nat) (hb : 0<b) (h : c + b^n ≤ a) :
    let x := a-c
    let q := x / (b^n)
    0 < q ∧ a = c + value b (code b n (x % b^n)) + b^n*q := by
  have e : 0<b^n := Nat.pow_pos hb
  have hq := (Nat.div_lt_iff_lt_mul (x:=a-c) (y:=1) e)
  have hd := Nat.div_add_mod (a-c) (b^n)
  dsimp
  rw [decode _ _ _ hb (Nat.mod_lt _ e)]
  omega

-- Multiplication by a path of leading coefficient one keeps the first change.
structure Jet where
  a : Int
  b : Int
  c : Int
  d : Int

def product (u v : Jet) : Jet :=
  ⟨u.a*v.a, u.a*v.b+u.b*v.a, u.a*v.c+u.b*v.b+u.c*v.a,
    u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a⟩

def split (u v : Jet) : Jet :=
  let a := u.a+v.a
  let b := u.b+v.b-a
  let c := u.c+v.c-b
  ⟨a,b,c,u.d+v.d-c⟩

def leaf : Jet := ⟨1,0,0,0⟩

def four (turn : Bool) : Jet :=
  let pair := split leaf leaf
  if turn then split leaf (split leaf pair) else split pair pair

def frame (a b c d : Bool) : Jet :=
  split (split (four a) (split (four b) (four c)))
    (split (split (split (four d) leaf) leaf) leaf)

def diff (x y : Jet) : Jet := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

def first := diff (frame true false false false) (frame false false false false)
def second := diff (frame true false false false) (frame false true false false)
def third := diff (frame true false false true) (frame false true true false)

theorem switches (x y z : Int) :
    let p : Jet := ⟨1,x,y,z⟩
    (product p first).a = 0 ∧ (product p first).b = -1 ∧
    (product p second).a = 0 ∧ (product p second).b = 0 ∧
    (product p second).c = -1 ∧ product p third = ⟨0,0,0,-1⟩ := by
  have a : first.a = 0 ∧ first.b = -1 := by constructor <;> rfl
  have b : second.a = 0 ∧ second.b = 0 ∧ second.c = -1 := by exact ⟨rfl,rfl,rfl⟩
  have c : third = ⟨0,0,0,-1⟩ := by rfl
  simp [product,a.1,a.2,b.1,b.2.1,b.2.2,c]

end Splitting.Digits
