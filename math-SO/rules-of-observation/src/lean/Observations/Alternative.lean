import Observations.Cycles
import Observations.Words

/-! One extra binary split. Every abbreviation is already present in
the original finite table, even when the first later return is immediate. -/
namespace Observations.Alternative
open Cycles Tables

inductive Name (bound : Nat) where
  | seed
  | idle
  | label (n : Nat) (valid : 2 ≤ n ∧ n ≤ bound)

open Name
variable {b p r i j : Nat}

def indexed (b n : Nat) := if h : 2 ≤ n ∧ n ≤ b then label (bound:=b) n h else seed

def names (b : Nat) : List (Name b) := seed :: idle :: ((List.range (b+1)).map (indexed b))

theorem finite_names (v : Name b) : v ∈ names b := by
  cases v with
  | seed => simp [names]
  | idle => simp [names]
  | label n h =>
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n,?_,?_⟩))
    · rw [List.mem_range]; omega
    · simp [indexed,h]

def split : Name b → List (Name b)
  | seed => [seed,idle]
  | idle => [idle,idle]
  | label n _ => [seed,indexed b (n-1)]

def original (v : Name b) (w : List (Name b)) := w = split v

def added (p : Nat) (v : Name b) (w : List (Name b)) :=
  original v w ∨ (v = indexed b p ∧ w = [seed,indexed b b])

def sizeOfName : Name b → Nat
  | seed => 1
  | idle => 0
  | label n _ => n

theorem read_seed (b : Nat) : sizeOfName (seed : Name b) = 1 := rfl

def measure (w : List (Name b)) := (w.map sizeOfName).sum

theorem measured (u v : List (Name b)) :
    measure (u ++ v) = measure u + measure v := by simp [measure]

theorem index_read (h : 0 < i) (l : i ≤ b) : sizeOfName (indexed b i) = i := by
  unfold indexed
  split
  · rfl
  · change 1 = i; omega

theorem initial_step (v : Name b) : measure (split v) = sizeOfName v := by
  cases v with
  | seed | idle => rfl
  | label n h =>
    have e := index_read (by omega : 0 < n-1) (by omega : n-1 ≤ b)
    simp only [measure,split,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,e,read_seed,show sizeOfName (label n h) = n by rfl]
    omega

theorem binary (p : Nat) {v : Name b} {w} (h : added p v w) : w.length = 2 := by
  rcases h with h|⟨_,rfl⟩
  · rw [show w = split v from h]
    cases v <;> rfl
  rfl

theorem changed_rule (hp : 2 ≤ p) (hr : 0 < r) (l : b+1 = p+r) :
    ¬ original (indexed b p) [seed,indexed b b] := by
  intro e
  have f := initial_step (indexed b p)
  rw [← show [seed,indexed b b] = split (indexed b p) from e] at f
  simp only [measure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    index_read (by omega : 0 < b) (Nat.le_refl b),
    index_read (by omega : 0 < p) (by omega : p ≤ b),read_seed] at f
  omega

theorem count_copies (n : Nat) :
    measure (copies [(seed : Name b)] n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,measured,ih,show measure [(seed : Name b)] = 1 by rfl]; omega

theorem measure_perm {s t : List (Name b)} (h : s.Perm t) : measure s = measure t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [measure,List.map_cons,List.sum_cons] at *; omega
  | swap => simp only [measure,List.map_cons,List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem original_equal {s t : List (Name b)} (h : Eqw original s t) :
    measure s = measure t := by
  induction h with
  | order e => exact measure_perm e
  | rule e =>
    rw [show _ = split _ from e,initial_step]; simp [measure]
  | back _ i => exact i.symm
  | chain _ _ i j => exact i.trans j
  | extra _ _ i => rw [measured,measured,i]

theorem faithful (b i j : Nat) : SameMaps (original (b:=b)) i j ↔ i=j := by
  refine ⟨fun h => ?_,fun e => by subst j; exact fun _ _ => same _⟩
  have f := original_equal (reduce_to_letters.mp h seed)
  rwa [count_copies,count_copies] at f

theorem pattern_trans {k : Nat} (u : Pattern p r i j) (v : Pattern p r j k) :
    Pattern p r i k := by
  rcases u with rfl|⟨b,d,x⟩
  · exact v
  rcases v with rfl|⟨_,a,y⟩
  · exact .inr ⟨b,d,x⟩
  exact .inr ⟨b,a,x.trans y⟩

theorem monitor (hp : 2 ≤ p) (hr : 0 < r) (l : b+1 = p+r) {s t : List (Name b)}
    (h : Eqw (added p) s t) : Pattern p r (measure s) (measure t) := by
  induction h with
  | order e => exact .inl (measure_perm e)
  | rule e =>
    rcases e with e|⟨rfl,rfl⟩
    · exact .inl (original_equal (.rule e))
    have e : measure [indexed b p] = p := by
      simp [measure,index_read (by omega : 0 < p) (by omega : p ≤ b)]
    have g : measure [seed,indexed b b] = p+r := by
      simp [measure,index_read (by omega : 0 < b) (Nat.le_refl b),read_seed]; omega
    rw [e,g]
    exact .inr ⟨by omega,by omega,(Nat.add_mod_right _ _).symm⟩
  | back _ i => exact pattern_swap i
  | chain _ _ i j => exact pattern_trans i j
  | extra _ _ i => rw [measured,measured]; exact pattern_sum i _
theorem unfold_index (p : Nat) (h : 0 < i) (u : i ≤ b) :
    Eqw (added p) [indexed b i] (copies [seed] i) := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    by_cases f : 2 ≤ n
    · have prev := ih (n-1) (by omega) (by omega) (by omega)
      have e : Eqw (added p) [indexed b n] [seed,indexed b (n-1)] := by
        rw [indexed,dite_eq_left ⟨f,u⟩]
        exact .rule (.inl rfl)
      have g : copies [(seed : Name b)] n = [seed] ++ copies [seed] (n-1) := by
        conv => lhs; rw [show n=n-1+1 by omega,copies]
      rw [g]
      exact e.chain (in_front [seed] prev)
    have e : n = 1 := by omega
    subst n
    rw [copies_one]
    simp only [indexed,show ¬(2 ≤ 1 ∧ 1 ≤ b) by omega,↓reduceDIte]
    exact same _

theorem extra_step (hp : 2 ≤ p) (hr : 0 < r) (l : b+1 = p+r) :
    Eqw (added (b:=b) p) (copies [seed] p) (copies [seed] (p+r)) := by
  have u := unfold_index p (by omega : 0 < p) (by omega : p ≤ b)
  have f : Eqw (added p) [indexed b p] [seed,indexed b b] := .rule (.inr ⟨rfl,rfl⟩)
  rw [← l,copies]
  exact u.back.chain (f.chain (in_front [seed] (unfold_index p (by omega) (Nat.le_refl _))))

theorem seed_compare (hp : 2 ≤ p) (hr : 0 < r) (l : b+1 = p+r) (g : Pattern p r i j) :
    Eqw (added (b:=b) p) (copies [seed] i) (copies [seed] j) := by
  let R (a d : Nat) := Eqw (added (b:=b) p) (copies [seed] a) (copies [seed] d)
  have e : Equivalence R := ⟨fun _ => same _,fun h => Eqw.back h,fun h g => Eqw.chain h g⟩
  exact suffices_pattern e (fun _ _ _ _ h n => advance h n) (by omega : 0 < p)
    (extra_step hp hr l) g

theorem idle_copies (p : Nat) (h : 0 < i) : Eqw (added (b:=b) p) (copies [idle] i) [idle] := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases z : i = 0
    · subst i; rw [copies_one]; exact same _
    have e : Eqw (added (b:=b) p) [idle] [idle,idle] := .rule (.inl rfl)
    exact (in_front [idle] (ih (by omega))).chain e.back

theorem arbitrary_cycle (hp : 2 ≤ p) (hr : 0 < r) (l : b+1 = p+r)
    (hi : 0 < i) (hj : 0 < j) : SameMaps (added (b:=b) p) i j ↔ Pattern p r i j := by
  rw [reduce_to_letters]
  constructor
  · intro h
    have g := monitor hp hr l (h seed)
    rwa [count_copies,count_copies] at g
  intro h x
  cases x with
  | seed => exact seed_compare hp hr l h
  | idle => exact (idle_copies p hi).chain (idle_copies p hj).back
  | label n w =>
    have e := unfold_index p (by omega : 0 < n) w.2
    rw [indexed,dite_eq_left w] at e
    refine (copies_preserve e i).chain (Eqw.chain ?_ (copies_preserve e j).back)
    rw [copies_mul,copies_mul,Nat.mul_comm n i,Nat.mul_comm n j]
    exact seed_compare hp hr l (pattern_scale h n)

end Observations.Alternative
