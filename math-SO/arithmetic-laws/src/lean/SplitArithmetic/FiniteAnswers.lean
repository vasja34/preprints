import SplitArithmetic.Primes
import SplitArithmetic.Exclusion

/-! Equality of images after reduction. We do not take abstract
quotient rings of lattices of different ranks. -/
namespace SplitArithmetic

def simulates (m n q : ℕ) :=
  ∀ T, permitted m T → ∃ S, permitted n S ∧
    ∀ v, ∃ w : Plane, act S v = act T v + (q:ℤ) • w

def answers (m n R : ℕ) :=
  (∀ D : ℕ, D ∣ R → (spectrum m D ↔ spectrum n D)) ∧
  (∀ q : ℕ, q ∣ R → simulates m n q ∧ simulates n m q)

theorem decrease {n m : ℕ} (g : m ∣ n) (q : ℕ) : simulates n m q :=
  fun T h => ⟨T, dvd_trans (Nat.cast_dvd_cast g) h, fun _ => ⟨0, by simp⟩⟩

theorem adjust {T : Op} {q n : ℕ} (x : ℤ) (h : (n:ℤ) ∣ T.c+q*x) :
    ∃ S, permitted n S ∧ ∀ v, ∃ w : Plane, act S v = act T v + (q:ℤ) • w := by
  refine ⟨⟨T.a,T.b,T.c+q*x,T.d⟩,h,fun v => ⟨(0,x*v.1),?_⟩⟩
  ext <;> simp [act]
  ring

theorem prime_match {p q : ℕ} (g : p ≡ 1 [MOD q]) (m : ℕ) :
    simulates m (m*p) q := by
  intro T h
  obtain ⟨r,u⟩ := Nat.modEq_iff_dvd.mp g.symm
  apply adjust (r*T.c)
  rw [← mul_assoc, ← u, Nat.cast_one,Nat.cast_mul,
    show T.c+((p:ℤ)-1)*T.c = T.c*p by ring]
  exact mul_dvd_mul h (dvd_refl _)

theorem zero_match {q m : ℕ} (g : q ∣ m) : simulates m 0 q := by
  intro T h
  obtain ⟨r,u⟩ := dvd_trans (Nat.cast_dvd_cast g) h
  apply adjust (-r)
  rw [mul_neg,u,add_neg_cancel]
  exact dvd_zero _

theorem finite_answers (m : ℕ) {R : ℕ} (h : 0 < R) :
    ∃ n : ℕ, m < n ∧ answers m n R := by
  rcases Nat.eq_zero_or_pos m with rfl|b
  · refine ⟨R^2,by positivity,fun D v => ?_,fun q g =>
      ⟨decrease (dvd_zero _) _,zero_match (dvd_trans g (dvd_pow_self _ (by decide)))⟩⟩
    have hd := Nat.pos_of_dvd_of_pos v h
    exact iff_of_false (fun e => zero_empty e.1 e.2)
      (fun e => excludes_square hd (inherited (pow_dvd_pow_of_dvd v 2) e.2))
  obtain ⟨p,hp,_,v,u⟩ := select_prime m h
  refine ⟨m*p,lt_mul_of_one_lt_right b hp.one_lt,?_,fun q g =>
    ⟨prime_match (v.of_dvd g) _,decrease (dvd_mul_right _ _) _⟩⟩
  intro D d
  exact and_congr_right' (u D d).symm

theorem finite_list (m : ℕ) (s : Finset ℕ) (h : 0 ∉ s) :
    ∃ n : ℕ, m < n ∧ ∀ d ∈ s,
      (spectrum m d ↔ spectrum n d) ∧ simulates m n d ∧ simulates n m d := by
  have p : 0 < ∏ d ∈ s, d := Finset.prod_pos
    (fun d v => Nat.pos_of_ne_zero (fun g => h (g ▸ v)))
  obtain ⟨n,a,b,c⟩ := finite_answers m p
  refine ⟨n,a,?_⟩
  intro d v
  have t : d ∣ ∏ d ∈ s, d := Finset.dvd_prod_of_mem (fun x => x) v
  exact ⟨b d t,c d t⟩

end SplitArithmetic
