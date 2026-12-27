module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

/-! A query (p,k) asks for depth k+1 at p. The cap is imposed on every finite product, before any bound on the support is inferred. -/

namespace SmithEntropy.Layers

open Function Finset

abbrev Prime := {p : ℕ // p.Prime}
abbrev Query := Prime × ℕ
abbrev Profile := Query → ℕ

def charge (x : Profile) (q : Query) := q.1.val ^ x q
def cost (x : Profile) (s : Finset Query) := ∏ q ∈ s, charge x q

structure Valid (B r : ℕ) (x : Profile) : Prop where
  width : ∀ q, x q ≤ r
  down : ∀ (p : Prime) {i k : ℕ}, i ≤ k → x (p,k) ≤ x (p,i)
  budget : ∀ s, cost x s ≤ B

def primes (B : ℕ) : Finset Prime := (Nat.primesLE B).subtype Nat.Prime
def grid (B : ℕ) := ((primes B) ×ˢ range B).filter (fun q => q.1.val ^ (q.2+1) ≤ B)
def takes (p : Prime) (k : ℕ) := (range k).image (fun j => (p,j))
def declared (p : Prime) (k : ℕ) : Profile :=
  fun q => if q.1 = p ∧ q.2 < k then 1 else 0

variable {B r : ℕ} {x y : Profile}

theorem charge_pos (x : Profile) (q : Query) : 0 < charge x q := pow_pos q.1.property.pos _
theorem cost_pos (x : Profile) (s : Finset Query) : 0 < cost x s :=
  prod_pos (fun i _ => charge_pos x i)

theorem cost_mono (x : Profile) {s t : Finset Query} (h : s ⊆ t) : cost x s ≤ cost x t :=
  prod_le_prod_of_subset_of_one_le h (fun i _ _ => charge_pos x i)

theorem order_of_support {s : Finset Query} (support : ∀ q ∉ s, x q = 0) (t : Finset Query) :
    cost x t ≤ cost x s := by
  apply (cost_mono x (subset_union_right (s₁:=s) (s₂:=t))).trans
  apply le_of_eq
  symm
  exact prod_subset subset_union_left fun q _ h => by simp [charge,support q h]

@[simp] theorem mem_primes (p : Prime) : p ∈ primes B ↔ p.val ≤ B := by
  rw [primes,mem_subtype,Nat.mem_primesLE]; exact and_iff_left p.property

theorem one_layer (p : Prime) (k : ℕ) : p.val ≤ p.val ^ (k+1) :=
  (pow_one p.val).symm.le.trans (Nat.pow_le_pow_right p.property.pos (by omega))

@[simp] theorem mem_grid (q : Query) : q ∈ grid B ↔ q.1.val ^ (q.2+1) ≤ B := by
  rw [grid,mem_filter,mem_product,mem_primes,mem_range]
  refine ⟨And.right, fun h => ⟨⟨(one_layer _ _).trans h,?_⟩,h⟩⟩
  exact (Nat.lt_succ_self q.2).trans_le ((Nat.lt_pow_self q.1.property.one_lt).le.trans h)

@[simp] theorem mem_takes (p : Prime) (k : ℕ) (q : Query) :
    q ∈ takes p k ↔ q.1 = p ∧ q.2 < k := by
  rcases q with ⟨a,b⟩
  simp [takes,eq_comm,and_comm]

theorem first_cost (p : Prime) (k : ℕ) :
    cost (declared p k) (takes p k) = p.val ^ k := by
  unfold cost takes
  rw [prod_image (show Set.InjOn (fun j => (p,j)) _ from
    fun _ _ _ _ e => congrArg Prod.snd e)]
  have e (j : ℕ) (hj : j ∈ range k) : charge (declared p k) (p,j) = p.val := by
    simp [charge, declared, mem_range.mp hj]
  rw [prod_congr rfl e,prod_const,card_range]

theorem cyclic {p : Prime} {k : ℕ} (h : p.val ^ k ≤ B) (hr : 0 < r) :
    Valid B r (declared p k) := by
  refine ⟨fun q => ?_, fun a i j hij => ?_, fun s => ?_⟩
  · unfold declared; split <;> omega
  · unfold declared; dsimp; split <;> split <;> grind
  · apply (order_of_support (s:=takes p k) (fun q hq => ?_) s).trans
    · exact (first_cost p k).le.trans h
    · exact ite_eq_right (mt (mem_takes p k q).mpr hq)

theorem trivial_case (h : 1 ≤ B) (r : ℕ) : Valid B r 0 :=
  ⟨by simp,by simp,fun s => by simpa [cost,charge] using h⟩

theorem Valid.visible (h : Valid B r x) {q : Query} (a : 0 < x q) :
    q ∈ grid B := by
  rw [mem_grid,←first_cost]
  apply le_trans _ (h.budget (takes q.1 (q.2+1)))
  unfold cost; apply Finset.prod_le_prod
  intro t ht
  obtain ⟨e,l⟩ := (mem_takes _ _ t).mp ht
  unfold charge
  apply Nat.pow_le_pow_right t.1.property.pos
  rw [declared,ite_eq_left ⟨e,l⟩]
  change 1 ≤ x (t.1,t.2)
  rw [e]
  exact a.trans_le (h.down _ (Nat.le_of_lt_succ l))

theorem Valid.outside (h : Valid B r x) {q : Query} (a : q ∉ grid B) : x q = 0 :=
  Nat.eq_zero_of_not_pos (fun b => a (h.visible b))

def order (B : ℕ) (x : Profile) := cost x (grid B)

end SmithEntropy.Layers
