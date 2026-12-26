module

public import SmithLayers.Scaling
public import SmithLayers.Profile

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N] {p : Chain n}
variable (A B C : AddSubgroup M)
open Finset

variable {I : Type} [Fintype I] {q : I → ℕ} {d : ℕ}

abbrev Model {I : Type} (q : I → ℕ) (d : ℕ) :=
  (∀ i, ZMod (q i)) × (Fin d → ℤ)

theorem mod_model (e : M ≃+ Model q d) (h : ∀ i, q i ≠ 0) (m : ℕ) :
    Nat.card (Mod M m) = (∏ i, m.gcd (q i)) * m^d := by
  rw [Nat.card_congr (transportMod e m).toEquiv,Nat.card_congr (mod_product m).toEquiv,
    Nat.card_prod,mod_parts _ _ h,mod_free,Fintype.card_fin]

theorem pin_product (e : Defect A B C ≃+ Model q d) (h : ∀ i, q i ≠ 0)
    (p : Chain n) {m : ℕ} (a : p.a (Fin.last n) = m) :
    index A B C p = (∏ i, m.gcd (q i)) * m^d := by
  rw [index_eq,a,mod_model e h]

def exps (q : I → ℕ) (l : Nat.Primes) (i : I) := (q i).factorization l.val

theorem pin_power (e : Defect A B C ≃+ Model q d) (h : ∀ i, q i ≠ 0)
    (p : Chain n) (l : Nat.Primes) (k : ℕ) (a : p.a (Fin.last n) = l.val^k) :
    index A B C p = l.val ^ mass d (exps q l) univ k := by
  have g (i : I) : (l.val^k).gcd (q i) = l.val ^ min k (exps q l i) := by
    simpa only [Measure.value_eq,Int.natAbs_natCast,Int.natCast_ne_zero.mpr (h i),
      ↓reduceIte,exps] using prime_gcd l k (q i)
  rw [pin_product A B C e h _ a,mass,pow_add,mul_comm d, pow_mul,Finset.prod_congr rfl
    (fun i _ => g i),Finset.prod_pow_eq_pow_sum,mul_comm]

/-- A witness for every positive target. Actual readings may use any shorter chain. -/
def consecutive (k : ℕ) : Chain k where
  a i := i.val+1
  l i := i.castSucc
  r _ := 0
  first := rfl
  left i := by simp
  right i := Fin.succ_pos i
  add i := by simp

def powers (l : Nat.Primes) (j : ℕ) := consecutive (l.val^j-1)

theorem ends (l : Nat.Primes) (j : ℕ) :
    (powers l j).a (Fin.last _) = l.val^j := by
  simpa [powers,consecutive] using Nat.sub_add_cancel (show 1 ≤ l.val^j from pow_pos l.2.pos j)

def measured (l : Nat.Primes) (j : ℕ) := Nat.log l.val (index A B C (powers l j))

theorem profile (e : Defect A B C ≃+ Model q d) (h : ∀ i, q i ≠ 0)
    (l : Nat.Primes) (j : ℕ) :
    measured A B C l j = mass d (exps q l) univ j := by
  rw [measured,pin_power A B C e h _ l j (ends l j),Nat.log_pow l.2.one_lt]

theorem independent (p : Chain n) (l : Nat.Primes) (j : ℕ) (a : p.a (Fin.last n) = l.val^j) :
    Nat.log l.val (index A B C p) = measured A B C l j := by
  rw [measured,index_eq,index_eq,a,ends]

end SmithLayers.Pins
