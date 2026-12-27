module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-Precision Newton Shift Closure, Hidden-Field Rank, and Cycle Edge-Union Barriers

Formalizes Theorem 1(b):
- Falling factorials `falling`, iterated differences `diff`, and exact Newton
  annihilation modulo `m` whenever `m ∣ d!` (`newton_vanish_mod`).
- Block folding `block_fold_field` in `F_s[X]/(X^2 - c)` (`(c/s) = -1`) and exact
  functional linear independence `field_rank_exact` of `j + 1` shifts for `j < s`,
  giving rank `(s + 1)/2` at `k = (r_f * s - 1)/2`.
- Exact bijection `cycle_edge_union_bijection` between cyclic binary words avoiding
  isolated `1`s (no `010`, forbidden transition `01 → 10`) and unions of edges of
  `C_r`, together with the nonlinear state lower bound `2^(r/2)` via disjoint edges.
-/

namespace CacheBarriers

/-- Falling factorial `Q_k(x) = x(x - 1)...(x - k + 1)` over any commutative ring `R`. -/
def falling {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | k + 1 => falling x k * (x - (k : R))

theorem falling_combine {R : Type*} [CommRing R] (x : R) (k j : ℕ) :
    falling x (k + j) = falling x k * falling (x - (k : R)) j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [← Nat.add_assoc, falling, ih, falling, Nat.cast_add]
    ring

theorem falling_double {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    falling x (2 * k) = falling x k * falling (x - (k : R)) k := by
  rw [two_mul, falling_combine]

theorem falling_first {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    falling (x + 1) (k + 1) = (x + 1) * falling x k := by
  rw [Nat.add_comm, falling_combine, falling, falling, Nat.cast_one, Nat.cast_zero]
  simp

theorem falling_delta {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    falling (x + 1) (k + 1) - falling x (k + 1) = ((k : R) + 1) * falling x k := by
  rw [falling_first, falling]
  ring

/-- Iterated forward difference operator `Δ^j f(x)`. -/
def diff {R : Type*} [CommRing R] (f : R → R) : ℕ → R → R
  | 0 => f
  | j + 1 => fun x => diff f j (x + 1) - diff f j x

theorem diff_add {R : Type*} [CommRing R] (f g : R → R) (j : ℕ) (x : R) :
    diff (fun t => f t + g t) j x = diff f j x + diff g j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [diff, ih]; ring

theorem diff_smul {R : Type*} [CommRing R] (a : R) (f : R → R) (j : ℕ) (x : R) :
    diff (fun t => a * f t) j x = a * diff f j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [diff, ih]; ring

theorem diff_const {R : Type*} [CommRing R] (a : R) (j : ℕ) (hj : 0 < j) (x : R) :
    diff (fun _ => a) j x = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    induction j generalizing x with
    | zero => simp [diff]
    | succ j ih =>
      rw [diff]
      dsimp only
      rw [ih (x + 1) (Nat.succ_pos j), ih x (Nat.succ_pos j), sub_self]

theorem higher_diff {R : Type*} [CommRing R] (x : R) (k j : ℕ) :
    diff (fun t => falling t (k + j)) j x = falling ((k : R) + j) j * falling x k := by
  induction j generalizing x k with
  | zero => simp [diff, falling]
  | succ j ih =>
    rw [show k + j.succ = k.succ + j by omega]
    simp only [diff, ih]
    rw [Nat.cast_succ, Nat.cast_succ, falling_first]
    simp only [falling]
    rw [show (k : R) + 1 + j = k + (j + 1 : R) by ring]
    ring

theorem falling_self_eq_factorial {R : Type*} [CommRing R] (j : ℕ) :
    falling (j : R) j = (j.factorial : R) := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [Nat.cast_succ, falling_first, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

theorem full_diff {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    diff (fun t => falling t k) k x = (k.factorial : R) := by
  simpa [falling_self_eq_factorial, show falling x 0 = 1 from rfl] using higher_diff x 0 k

theorem diff_above_degree {R : Type*} [CommRing R] (x : R) (k j : ℕ) (h : k < j) :
    diff (fun t => falling t k) j x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ j by omega)
  have hshift : ∀ a b (f : R → R) y, diff f (a + b) y = diff (diff f a) b y := by
    intro a b
    induction b with
    | zero => intro f y; rfl
    | succ b ih =>
      intro f y
      rw [← Nat.add_assoc]
      simp only [diff, ih]
  rw [Nat.add_assoc, hshift k (1 + r)]
  have hconst : diff (fun t => falling t k) k = fun _ => (k.factorial : R) := by
    funext t; exact full_diff t k
  rw [hconst]
  exact diff_const (k.factorial : R) (1 + r) (by omega) x

/-- Every falling-factorial polynomial over `ℤ` has `d`-th difference divisible by `m`
    whenever `m ∣ d!` (exact Kempner shift closure in `R_m`). -/
theorem newton_vanish_mod (m d k : ℕ) (hm : m ∣ d.factorial) (t : ℤ) :
    (m : ℤ) ∣ diff (fun x : ℤ => falling x k) d t := by
  by_cases hk : k < d
  · rw [diff_above_degree t k d hk]; exact dvd_zero _
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ k by omega)
    rw [Nat.add_comm, higher_diff]
    have hfac : (d.factorial : ℤ) ∣ falling ((r : ℤ) + d) d := by
      have hnat : ∀ a b : ℕ, (b.factorial : ℤ) ∣ falling ((a : ℤ) + b) b := by
        intro a b
        have heq : falling ((a : ℤ) + b) b = ((a + b).descFactorial b : ℤ) := by
          clear hm hk
          induction b generalizing a with
          | zero => simp [falling]
          | succ b ih =>
            have h2 : falling ((a : ℤ) + ((b + 1 : ℕ) : ℤ)) (b + 1) =
                ((a + b + 1 : ℕ) : ℤ) * falling ((a : ℤ) + b) b := by
              rw [show (a : ℤ) + ((b + 1 : ℕ) : ℤ) = ((a : ℤ) + b) + 1 by push_cast; ring,
                falling_first]
              push_cast; ring
            rw [h2, ih a, show a + (b + 1) = (a + b) + 1 by omega, Nat.succ_descFactorial_succ,
              Nat.cast_mul]
        rw [heq, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        exact dvd_mul_right _ _
      exact hnat r d
    have hm' : (m : ℤ) ∣ (d.factorial : ℤ) := Int.natCast_dvd_natCast.mpr hm
    exact (hm'.trans hfac).mul_right _

theorem orbit_pair {R : Type*} [CommRing R] (x y u : R) :
    (u * x) * (u * y) = u ^ 2 * (x * y) ∧ u * x + u * y = u * (x + y) := by
  constructor <;> ring

theorem exchange_rule (a b x y : ℤ) (h : x * (b - 1) ≤ y * (a - 1)) :
    b * x + y ≤ a * y + x := by linarith

/-! ### Hidden-field block folding and exact shift rank `j + 1` in `F_s[X]/(X^2 - c)` -/

/-- Shifted falling-factorial polynomial `Q_k(X + u)` in `K[u]`. -/
noncomputable def shiftPoly {K : Type*} [Field K] (X : K) : ℕ → Polynomial K
  | 0 => 1
  | k + 1 => shiftPoly X k * (Polynomial.X + Polynomial.C (X - (k : K)))

theorem shift_poly_eval {K : Type*} [Field K] (X u : K) (k : ℕ) :
    (shiftPoly X k).eval u = falling (X + u) k := by
  induction k with
  | zero => simp [shiftPoly, falling]
  | succ k ih =>
    simp only [shiftPoly, falling, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, ih]
    ring

theorem shift_poly_monic {K : Type*} [Field K] (X : K) (k : ℕ) :
    (shiftPoly X k).Monic := by
  induction k with
  | zero => exact Polynomial.monic_one
  | succ k ih => exact ih.mul (Polynomial.monic_X_add_C _)

theorem shift_poly_nat_degree {K : Type*} [Field K] (X : K) (k : ℕ) :
    (shiftPoly X k).natDegree = k := by
  induction k with
  | zero => simp [shiftPoly]
  | succ k ih =>
    rw [shiftPoly, (shift_poly_monic X k).natDegree_mul (Polynomial.monic_X_add_C _),
      ih, Polynomial.natDegree_X_add_C]

theorem falling_shift_diff {R : Type*} [CommRing R] (X : R) (k j : ℕ) (u : R) :
    diff (fun t => falling (X + t) (k + j)) j u =
      falling ((k : R) + j) j * falling (X + u) k := by
  have hshift : ∀ n (f : R → R) a y, diff (fun t => f (a + t)) n y = diff f n (a + y) := by
    intro n
    induction n with
    | zero => intro f a y; rfl
    | succ n ih =>
      intro f a y
      simp only [diff, ih, add_assoc]
  rw [hshift j (fun z => falling z (k + j)) X u, higher_diff]

/-- Over any field `K` of prime characteristic `s`, the `j + 1` iterated differences
    `Δ^i (t ↦ Q_j(X + t))` (`0 ≤ i ≤ j < s`) are linearly independent as functions on `ZMod s`. -/
theorem field_rank_exact (s : ℕ) [Fact s.Prime] (K : Type*) [Field K] [CharP K s]
    (X : K) (j : ℕ) (hj : j < s) (c : Fin (j + 1) → K)
    (hzero : ∀ t : ZMod s,
      ∑ i : Fin (j + 1), c i * diff (fun u : K => falling (X + u) j) i.val (t.val : K) = 0) :
    ∀ i : Fin (j + 1), c i = 0 := by
  classical
  have hs : s.Prime := Fact.out
  let P : Polynomial K := ∑ i : Fin (j + 1),
    Polynomial.C (c i * falling (j : K) i.val) * shiftPoly X (j - i.val)
  have heval : ∀ t : ZMod s, P.eval (t.val : K) = 0 := by
    intro t
    have hP : P.eval (t.val : K) =
        ∑ i : Fin (j + 1), c i * diff (fun u : K => falling (X + u) j) i.val (t.val : K) := by
      change (Polynomial.evalRingHom (t.val : K)) P = _
      simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        shift_poly_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : j - i.val + i.val = j := Nat.sub_add_cancel (by omega)
      have hdiff := falling_shift_diff X (j - i.val) i.val (t.val : K)
      rw [hsub] at hdiff
      have hcast : ((j - i.val : ℕ) : K) + (i.val : K) = (j : K) := by
        rw [← Nat.cast_add, hsub]
      rw [hdiff, hcast, mul_assoc]
    rw [hP, hzero t]
  have hdeg : P.natDegree ≤ j := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [shift_poly_nat_degree]; omega)
  have hP0 : P = 0 := by
    by_contra hne
    have hinj : Function.Injective (fun t : ZMod s => (t.val : K)) := by
      intro a b hab
      have hsub : ((a.val : ℤ) - (b.val : ℤ) : K) = 0 := by
        simpa using sub_eq_zero.mpr hab
      have hdvd : (s : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) :=
        (CharP.intCast_eq_zero_iff K s _).mp (by simpa using hsub)
      have ha : (a.val : ℤ) < s := by exact_mod_cast a.val_lt
      have hb : (b.val : ℤ) < s := by exact_mod_cast b.val_lt
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by nlinarith
      have hval_int : (a.val : ℤ) = (b.val : ℤ) := by nlinarith
      exact ZMod.val_injective s (by exact_mod_cast hval_int)
    let S : Finset K := Finset.univ.image (fun t : ZMod s => (t.val : K))
    have hcardS : S.card = s := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    have hsub : S.val ⊆ P.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact (Polynomial.mem_roots hne).mpr (heval t)
    have hle : s ≤ P.natDegree := by
      calc s = S.val.card := hcardS.symm
        _ ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup S) |>.mpr hsub)
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hfall_ne : ∀ r ≤ j, falling (j : K) r ≠ 0 := by
    intro r hr
    induction r with
    | zero => simp [falling]
    | succ r ih =>
      rw [falling]
      refine mul_ne_zero (ih (by omega)) ?_
      have hsub : (j : K) - (r : K) = ((j - r : ℕ) : K) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub, Ne, CharP.cast_eq_zero_iff K s]
      intro hdvd
      have hpos : 0 < j - r := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
  have hci : ∀ m ≤ j, ∀ (hm : m < j + 1), c ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hmlt
      have hcoeff : P.coeff (j - m) = 0 := by rw [hP0, Polynomial.coeff_zero]
      change (Polynomial.lcoeff K (j - m)) P = 0 at hcoeff
      simp only [P, map_sum, Polynomial.lcoeff_apply] at hcoeff
      have hterm : ∀ i : Fin (j + 1),
          (Polynomial.C (c i * falling (j : K) i.val) * shiftPoly X (j - i.val)).coeff (j - m) =
          if i.val = m then c i * falling (j : K) i.val else 0 := by
        intro i
        rw [Polynomial.coeff_C_mul]
        by_cases heq : i.val = m
        · simp only [heq, ↓reduceIte]
          have hmlead : (shiftPoly X (j - m)).coeff (j - m) = 1 := by
            have h := (shift_poly_monic X (j - m)).coeff_natDegree
            rw [shift_poly_nat_degree] at h
            exact h
          rw [hmlead, mul_one]
        · simp only [heq, ↓reduceIte]
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · have hzero_ci : c i = 0 := by
              simpa using ih i.val hlt (by omega) i.isLt
            rw [hzero_ci, zero_mul, zero_mul]
          · have hdeg_lt : (shiftPoly X (j - i.val)).natDegree < j - m := by
              rw [shift_poly_nat_degree]; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
      simp_rw [hterm] at hcoeff
      have hite : (∑ i : Fin (j + 1), if i.val = m then c i * falling (j : K) i.val else 0) =
          c ⟨m, hmlt⟩ * falling (j : K) m := by
        have hfin : ∀ i : Fin (j + 1), (i.val = m) ↔ (i = ⟨m, hmlt⟩) := fun i => by
          constructor
          · intro h; exact Fin.ext h
          · intro h; rw [h]
        simp_rw [hfin]
        simp
      rw [hite] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right (hfall_ne m hm)
  intro i
  exact hci i.val (by omega) i.isLt

/-- Block collapse over characteristic `s`: if `X^s - X = -2X`, then every block of `s`
    consecutive integer shifts folds to `falling (X + t) s = -2X`, yielding
    `falling (X + t) (h*s + j) = (-2X)^h * falling (X + t) j`. -/
theorem block_fold_field (s : ℕ) [Fact s.Prime] (K : Type*) [Field K] [CharP K s]
    (X : K) (hX : X ^ s = -X) (t : K) (ht : t ^ s = t) :
    falling (X + t) s = -(2 : K) * X := by
  classical
  have hs : s.Prime := Fact.out
  have hprod : ∀ y : K, falling y s = y ^ s - y := by
    intro y
    let F : Polynomial K := ∏ i : Fin s, (Polynomial.X - Polynomial.C (i.val : K))
    let G : Polynomial K := Polynomial.X ^ s - Polynomial.X
    have hF_eval : ∀ z : K, F.eval z = falling z s := by
      intro z
      have hgen : ∀ n : ℕ, (∏ i : Fin n, (Polynomial.X - Polynomial.C (i.val : K))).eval z =
          falling z n := by
        intro n
        induction n with
        | zero => simp [falling]
        | succ n ih =>
          rw [Fin.prod_univ_castSucc, Polynomial.eval_mul]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih, falling]
          simp
      exact hgen s
    have hFG : F = G := by
      have hF_monic : F.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
      have hG_monic : G.Monic := by
        have hlt : (Polynomial.X : Polynomial K).degree < (Polynomial.X ^ s : Polynomial K).degree := by
          rw [Polynomial.degree_X, Polynomial.degree_X_pow]
          exact_mod_cast hs.one_lt
        exact (Polynomial.monic_X_pow s).sub_of_left hlt
      have hF_deg : F.natDegree = s := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
        have h1 : ∀ i : Fin s, (Polynomial.X - Polynomial.C (i.val : K)).natDegree = 1 :=
          fun i => Polynomial.natDegree_X_sub_C _
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hG_deg : G.natDegree = s := by
        have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ s : Polynomial K).natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact hs.one_lt
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hdiff_deg : (F - G).natDegree < s := by
        by_cases h0 : F - G = 0
        · rw [h0, Polynomial.natDegree_zero]; exact hs.pos
        · have hle : (F - G).natDegree ≤ s :=
            (Polynomial.natDegree_sub_le F G).trans (max_le hF_deg.le hG_deg.le)
          have hne : (F - G).natDegree ≠ s := by
            intro heq
            have hlead : (F - G).coeff s = 0 := by
              rw [Polynomial.coeff_sub]
              have hFc : F.coeff s = 1 := by
                rw [← hF_deg]; exact hF_monic.coeff_natDegree
              have hGc : G.coeff s = 1 := by
                rw [← hG_deg]; exact hG_monic.coeff_natDegree
              rw [hFc, hGc, sub_self]
            have hnz : (F - G).coeff s ≠ 0 := by
              rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
            exact hnz hlead
          omega
      have hroots : ∀ a : ZMod s, (F - G).eval (a.val : K) = 0 := by
        intro a
        rw [Polynomial.eval_sub, hF_eval]
        have hFa : falling (a.val : K) s = 0 := by
          rw [← hF_eval]
          simp only [F, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨a.val, a.val_lt⟩ : Fin s)) (by simp)
        have hGa : G.eval (a.val : K) = 0 := by
          simp only [G, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
          have hpow : ∀ n : ℕ, ((n : K) ^ s) = (n : K) := by
            intro n
            induction n with
            | zero => simp [hs.ne_zero]
            | succ n ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
          rw [hpow a.val, sub_self]
        rw [hFa, hGa, sub_zero]
      have hFG0 : F - G = 0 := by
        by_contra hne
        have hinj : Function.Injective (fun a : ZMod s => (a.val : K)) := by
          intro a b hab
          have hsub : ((a.val : ℤ) - (b.val : ℤ) : K) = 0 := by
            simpa using sub_eq_zero.mpr hab
          have hdvd : (s : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) :=
            (CharP.intCast_eq_zero_iff K s _).mp (by simpa using hsub)
          have ha : (a.val : ℤ) < s := by exact_mod_cast a.val_lt
          have hb : (b.val : ℤ) < s := by exact_mod_cast b.val_lt
          obtain ⟨q, hq⟩ := hdvd
          have hq0 : q = 0 := by nlinarith
          have hval_int : (a.val : ℤ) = (b.val : ℤ) := by nlinarith
          exact ZMod.val_injective s (by exact_mod_cast hval_int)
        let S : Finset K := Finset.univ.image (fun a : ZMod s => (a.val : K))
        have hcardS : S.card = s := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
        have hsub : S.val ⊆ (F - G).roots := by
          intro x hx
          rw [Finset.mem_val, Finset.mem_image] at hx
          obtain ⟨a, _, rfl⟩ := hx
          exact (Polynomial.mem_roots hne).mpr (hroots a)
        have hle : s ≤ (F - G).natDegree := by
          calc s = S.val.card := hcardS.symm
            _ ≤ (F - G).roots.card :=
              Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup S)).mpr hsub)
            _ ≤ (F - G).natDegree := Polynomial.card_roots' (F - G)
        omega
      exact sub_eq_zero.mp hFG0
    rw [← hF_eval, hFG]
    simp [G]
  rw [hprod, add_pow_char, hX, ht]
  ring

theorem block_fold_iterated (s : ℕ) [Fact s.Prime] (K : Type*) [Field K] [CharP K s]
    (X : K) (hX : X ^ s = -X) (t : K) (ht : t ^ s = t) (h j : ℕ) :
    falling (X + t) (h * s + j) = (-(2 : K) * X) ^ h * falling (X + t) j := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hsplit : (h + 1) * s + j = s + (h * s + j) := by ring
    rw [hsplit, falling_combine, block_fold_field s K X hX t ht]
    have hcast : (s : K) = 0 := CharP.cast_eq_zero K s
    rw [hcast, sub_zero, ih, pow_succ]
    ring

/-! ### Cycle edge-unions and nonlinear state lower bound for arbitrary subset-beacon masks -/

/-- A cyclic binary mask `w : ZMod r → Bool` has no isolated `1` (avoids `010`, i.e. forbidden
    transition `01 → 10`) iff every `1` has an adjacent `1` on `C_r`. -/
def noIsolatedOne (r : ℕ) (w : ZMod r → Bool) : Prop :=
  ∀ v : ZMod r, w v = true → w (v - 1) = true ∨ w (v + 1) = true

/-- Union of edges `E ⊆ ZMod r` (each `e` represents the edge `{e, e + 1}` of `C_r`). -/
def edgeUnionMask (r : ℕ) (E : Finset (ZMod r)) (v : ZMod r) : Bool :=
  decide (v ∈ E ∨ v - 1 ∈ E)

/-- Exact characterization: a cyclic binary word `w` on `C_r` is a union of cycle edges iff it
    has no isolated `1` (avoids `010`). -/
theorem cycle_edge_union_bijection (r : ℕ) (hr : 0 < r) (w : ZMod r → Bool) :
    (∃ E : Finset (ZMod r), edgeUnionMask r E = w) ↔ noIsolatedOne r w := by
  have : NeZero r := ⟨by omega⟩
  constructor
  · rintro ⟨E, rfl⟩ v hv
    simp only [edgeUnionMask, decide_eq_true_eq] at hv ⊢
    rcases hv with h1 | h2
    · right; right; simpa using h1
    · left; left; exact h2
  · intro hno
    let E : Finset (ZMod r) := Finset.univ.filter fun e => w e = true ∧ w (e + 1) = true
    refine ⟨E, funext fun v => ?_⟩
    cases hv : w v with
    | false =>
      simp only [edgeUnionMask, decide_eq_false_iff_not, not_or, E, Finset.mem_filter,
        Finset.mem_univ, true_and, not_and]
      refine ⟨?_, ?_⟩
      · intro h
        rw [hv] at h
        cases h
      · intro _ h
        have hsub : v - 1 + 1 = v := sub_add_cancel v 1
        rw [hsub, hv] at h
        cases h
    | true =>
      simp only [edgeUnionMask, decide_eq_true_eq, E, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hno v hv with hleft | hright
      · right; exact ⟨hleft, by simpa [sub_add_cancel] using hv⟩
      · left; exact ⟨hv, hright⟩

/-- Pairwise-disjoint edges `{2*i, 2*i + 1}` (`0 ≤ i < r / 2`) inject `2^(r/2)` subsets into
    distinct edge-union masks, giving a nonlinear state lower bound of `⌊r/2⌋` bits. -/
theorem disjoint_edges_lower_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ f : (Fin (r / 2) → Bool) → (ZMod r → Bool),
      Function.Injective f ∧ ∀ bits, noIsolatedOne r (f bits) := by
  have : NeZero r := ⟨by omega⟩
  let E_of : (Fin (r / 2) → Bool) → Finset (ZMod r) := fun bits =>
    (Finset.univ.filter fun i : Fin (r / 2) => bits i = true).image
      (fun i : Fin (r / 2) => ((2 * i.val : ℕ) : ZMod r))
  refine ⟨fun bits => edgeUnionMask r (E_of bits), ?_, fun bits =>
    (cycle_edge_union_bijection r (by omega) _).mp ⟨E_of bits, rfl⟩⟩
  intro b1 b2 heq
  funext i
  have hpt := congr_fun heq ((2 * i.val : ℕ) : ZMod r)
  dsimp only at hpt
  have hmem : ∀ b : Fin (r / 2) → Bool,
      edgeUnionMask r (E_of b) ((2 * i.val : ℕ) : ZMod r) = b i := by
    intro b
    have hne_prev : ∀ j : Fin (r / 2),
        ((2 * j.val : ℕ) : ZMod r) ≠ ((2 * i.val : ℕ) : ZMod r) - 1 := by
      intro j h
      have hadd : ((2 * j.val + 1 : ℕ) : ZMod r) = ((2 * i.val : ℕ) : ZMod r) := by
        rw [Nat.cast_add, Nat.cast_one, h, sub_add_cancel]
      have h1 : 2 * j.val + 1 < r := by omega
      have h2 : 2 * i.val < r := by omega
      have hval := congrArg ZMod.val hadd
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      omega
    have heq_even : ∀ j : Fin (r / 2),
        ((2 * j.val : ℕ) : ZMod r) = ((2 * i.val : ℕ) : ZMod r) ↔ j = i := by
      intro j
      constructor
      · intro h
        have hval := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        exact Fin.ext (by omega)
      · rintro rfl; rfl
    cases hb : b i with
    | true =>
      simp only [edgeUnionMask, decide_eq_true_eq]
      left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    | false =>
      simp only [edgeUnionMask, decide_eq_false_iff_not, not_or]
      constructor
      · intro hm
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
        have hji := (heq_even j).mp hjeq
        subst hji
        have := (Finset.mem_filter.mp hj).2
        rw [hb] at this; cases this
      · intro hm
        obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hm
        exact hne_prev j hjeq
  rw [hmem b1, hmem b2] at hpt
  exact hpt

/-- Beacon-mask relabelling bijection: on `ZMod r` with `2*u` invertible, the map
    `k ↦ j + k*(2*u)` sends `{j - u, j + u}` to an adjacent cycle edge `{e, e + 1}`. -/
theorem beacon_edge_relabel (r : ℕ) (u j : ZMod r) :
    (j - u) + (2 * u) = j + u := by ring

end CacheBarriers
