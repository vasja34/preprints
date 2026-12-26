module

public import SmithLayers.ExtraSmith

@[expose] public section

noncomputable section
namespace SmithLayers.Extra
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

open SmithLayers.Tensor
def three : Nat.Primes := ⟨3,by decide⟩

theorem pair_divisors :
    Divisor (panel 4 pairs).transpose 1 1 ∧ Divisor (panel 4 pairs).transpose 2 5 ∧
    Divisor (panel 4 pairs).transpose 3 25 ∧ Divisor (panel 4 pairs).transpose 4 2250 := by
  have z (k : ℕ) (h : k ≤ 4) : Divisor (panel 4 pairs).transpose k
      (∏ j, factors 0 (Fin.castLE h j)) := by
    obtain ⟨u,r⟩ := initial_divisor pair_smith (list_sorted 0) h
    exact ⟨u,fun d => (iff_of_eq (propext
      ⟨fun t => by simpa only [Matrix.transpose_transpose] using DividesAll.transpose t,
        fun t => DividesAll.transpose t⟩)).trans (r d)⟩
  refine ⟨?_,?_,?_,?_⟩
  · have e := z 1 (by decide)
    rw [show (∏ j, factors 0 (Fin.castLE (show 1 ≤ 4 by decide) j)) = 1 by decide +kernel] at e
    exact e
  · have e := z 2 (by decide)
    rw [show (∏ j, factors 0 (Fin.castLE (show 2 ≤ 4 by decide) j)) = 5 by decide +kernel] at e
    exact e
  · have e := z 3 (by decide)
    rw [show (∏ j, factors 0 (Fin.castLE (show 3 ≤ 4 by decide) j)) = 25 by decide +kernel] at e
    exact e
  · have e := z 4 (by decide)
    rw [show (∏ j, factors 0 (Fin.castLE (show 4 ≤ 4 by decide) j)) = 2250 by decide +kernel] at e
    exact e

theorem first_one {n : ℕ} (h : 2 ≤ n) :
    ∃ i : Rows n, cut n pairs i (extra ()) = 1 := by
  have a : ({0,1} : Mask) ∈ short n := by
    apply is_short.mpr
    refine ⟨?_,by simp,?_⟩
    · simp [lights,Finset.insert_subset_iff]; omega
    · simpa using h
  refine ⟨.inr ⟨_,a⟩,?_⟩
  change pairs (Finset.card ({0,1}:Mask)) () = 1
  decide

theorem affine_one (a : ℕ) : ∃ i : Rows 4, cut 4 (affine 1 a) i (extra ()) = 1 := by
  have e : ({0}:Mask) ∈ short 4 := is_short.mpr ⟨by decide,by decide,by decide⟩
  refine ⟨.inr ⟨_,e⟩,?_⟩
  change affine 1 a (Finset.card ({0}:Mask)) () = 1
  simp [affine]

theorem all_fields (c : ℤ) (a : ℕ) (K : Type) [Field K] [DecidableEq K] :
    (intMatrixCast K (cut 4 (affine c a))).rank =
      595 + (if (5:K) = 0 then 0 else 2) + (if (90:K) = 0 then 0 else 1) := by
  classical
  have e : (90:K) * 3^a = 0 ↔ (90:K) = 0 := by
    constructor
    · intro z
      rcases mul_eq_zero.mp z with z|z
      · exact z
      have x := eq_zero_of_pow_eq_zero z
      rw [show (90:K) = 30*3 by ring,x,mul_zero]
    · intro z
      rw [z,zero_mul]
  rw [field_sum (enlarged c a).1.reform]
  simp only [long,padded,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Int.cast_one,
    Int.cast_zero,one_ne_zero,↓reduceIte, sum_const,card_univ,smul_eq_mul,mul_zero,
    mul_one,zero_add,cut_five.2.2.1,Fin.sum_univ_four]
  simp [factors,e]
  split_ifs <;> omega

theorem enlarged_index (c : ℤ) (a : ℕ) :
    (columns (cut 4 (affine c a))).relIndex (saturation (columns (cut 4 (affine c a)))) =
      2250*3^a := by
  rw [(enlarged c a).1.index,long,pad_volume,volume_all,Fin.prod_univ_four]
  have e : (90:ℤ) * 3^a ≠ 0 := by positivity
  simp [factors,e,Int.natAbs_mul,Int.natAbs_pow]
  ring

theorem at_three (c : ℤ) (a : ℕ) :
    (intMatrixCast ℚ (cut 4 (affine c a))).rank = 598 ∧
    (intMatrixCast (ZMod 3) (cut 4 (affine c a))).rank = 597 ∧
    (2250*3^a : ℕ).factorization 3 = a+2 := by
  let h : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [all_fields,all_fields,Nat.factorization_mul (by decide) (by positivity),
    add_apply, Nat.factorization_pow_self Nat.prime_three,
    show (2250:ℕ).factorization 3 = 2 by
      rw [show (2250:ℕ) = 3^2 * 250 by decide,Nat.factorization_mul (by decide) (by decide),
        add_apply,Nat.factorization_pow_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 250),add_zero]]
  exact ⟨by norm_num,by decide,by omega⟩



theorem exponent (a : ℕ) : padicValInt 3 (90*3^a) = a+2 := by
  have e := (at_three 1 a).2.2
  rw [← enlarged_index 1 a,(enlarged 1 a).1.index] at e
  have g := sum_exponents three (long a)
  have f : padicValInt three.val 5 = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
  simp only [long,padded,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr, padicValInt.one,
    padicValInt.zero, sum_const_zero,zero_add,Fin.sum_univ_four] at g
  change padicValInt three.val (90*3^a) = _
  simpa [factors,padicValInt.one,f] using g.trans e

theorem scaled_count (G : Type) [AddCommGroup G] (c : ℤ) (a : ℕ) :
    Nat.card (Solutions (cut 4 (affine c a)) G) =
      Nat.card G ^ 42 * killed G 5 ^ 2 * killed G (90*3^a) := by
  rw [solution_count (enlarged c a),long,pad_count,cut_five.2.2.2.1,Fin.prod_univ_four]
  simp [factors,killed_one]; ring

theorem scaled_spectrum (a k : ℕ) : Measure.spectrum three (long a) k = 42*k + min k (a+2) := by
  have f : padicValInt three.val 5 = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
  have h : (90:ℤ)*3^a ≠ 0 := by positivity
  have e : padicValInt three.val (90*3^a) = a+2 := exponent a
  simp only [Measure.spectrum,long,padded,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    one_ne_zero,↓reduceIte,padicValInt.one,_root_.min_zero, sum_const_zero,zero_add,
    sum_const,card_univ,smul_eq_mul,cut_five.2.2.2.1,Fin.sum_univ_four]
  simp [factors,padicValInt.one,f,h,e]

theorem in_and_out (c : ℤ) (a k : ℕ) :
    Nat.card (Solutions (cut 4 (affine c a)) (ZMod (3^k))) = 3 ^ (42*k + min k (a+2)) ∧
    Nat.card (Output (cut 4 (affine c a)) (ZMod (3^k))) = 3 ^ (172*k + min k (a+2)) := by
  have size : Fintype.card (Rows 4) = Fintype.card (Cols 4 Unit) + 130 := by
    rw [cut_five.2.1, (shape 4 Unit).2, Fintype.card_unit]
    decide
  have e := modular_count (enlarged c a) three k
  have g := output_count _ three k (enlarged c a) size
  rw [scaled_spectrum] at e g
  rw [show 130*k + (42*k + min k (a+2)) = 172*k + min k (a+2) by omega] at g
  exact ⟨e,g⟩

open AbsoluteShtuka.Laws in
theorem marked_depth {D : Data} (h : Arithmetic D) {I : Type} [Fintype I] [DecidableEq I]
    (U : D.q.M.Sub I) (c : ℤ) (a : ℕ) :
    full D three (amp I (cut 4 (affine c a))) (copies _ U) =
      (↑(a+2) : ℝ≥0∞) * dim D.q.M U := by
  rw [full_from_diagonal h three U (enlarged c a),enlarged_index,
    show three.val = 3 from rfl,(at_three c a).2.2,Nat.cast_add,Nat.cast_ofNat]


end SmithLayers.Extra
