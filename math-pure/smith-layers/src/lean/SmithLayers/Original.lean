module

public import SmithLayers.Eliminate

@[expose] public section
namespace SmithLayers
open Finset Pascal
variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- The heavy coefficient is −y. Use an independent coefficient for every
    light monomial through degree n, including degree zero. -/
def onHeavy (n : ℕ) (A : Mask → G) (y : G) : Prop :=
  ∀ I : Mask, I ⊆ range (2*(n+1)) → I.Nonempty → I.card ≤ n →
    ∑ J ∈ I.powerset, A J = y

def lowSum (n : ℕ) (A : Mask → G) (I : Mask) :=
  ∑ k ∈ range (n+1), ∑ J ∈ I.powersetCard k, A J

/-- The row with H absent has light support the complement of Y. X R
    is the coefficient at the monomial with support the complement of R. -/
def original (n : ℕ) (A X : Mask → G) (y : G) (stat : ℕ → G) : Prop :=
  onHeavy n A y ∧ ∀ d, 0 < d → d < n+1 → ∀ Y ∈ layer (2*(n+1)) d,
    moment (2*(n+1)) (n+1) X Y +
      (lowSum n A (range (2*(n+1)) \ Y) + stat d) = 0

def signAt (n : ℕ) := (-1:ℤ)^n
def solvedLow (n : ℕ) (y z : G) (J : Mask) :=
  (if J=∅ then y else 0) - signAt J.card • signAt n • z

theorem sign_twice (n : ℕ) (z : G) : signAt n • signAt n • z = z := by
  rw [← mul_smul,signAt,← mul_pow]
  simp

theorem solve_constant (n : ℕ) (y a : G) :
    solvedLow n y (signAt n • (y-a)) ∅ = a := by
  simp [solvedLow,sign_twice,show signAt 0=1 by simp [signAt]]

theorem heavy_solution (n : ℕ) (y z : G) : onHeavy n (solvedLow n y z) y := by
  intro I _ h _
  unfold solvedLow signAt
  rw [sum_sub_distrib,← sum_smul,sum_powerset_neg_one_pow_card_of_nonempty h]
  simp

theorem solve_heavy (A : Mask → G) (y z : G) (e : A ∅ = solvedLow n y z ∅) :
    onHeavy n A y ↔ ∀ I : Mask, I ⊆ range (2*(n+1)) → I.card ≤ n →
      A I = solvedLow n y z I := by
  constructor
  · intro h I
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      intro s c
      rcases I.eq_empty_or_nonempty with u|u
      · rwa [u]
      have a := (h I s u c).trans (heavy_solution n y z I s u c).symm
      have k := sub_eq_zero.mpr a
      rw [← sum_sub_distrib,sum_eq_single_of_mem I (mem_powerset.mpr (Subset.refl _))] at k
      · exact sub_eq_zero.mp k
      intro J t b
      have v := mem_powerset.mp t
      exact sub_eq_zero.mpr (ih J ⟨v,fun g => b (Subset.antisymm v g)⟩ (v.trans s)
        ((card_le_card v).trans c))
  · intro h I s u c
    rw [← heavy_solution n y z I s u c]
    apply sum_congr rfl
    intro J t
    have v := mem_powerset.mp t
    exact h J (v.trans s) ((card_le_card v).trans c)

theorem sum_level (n : ℕ) (I : Mask) (k : ℕ) (y z : G) :
    ∑ J ∈ I.powersetCard k, solvedLow n y z J =
    (if k=0 then y else 0) - (signAt k * I.card.choose k) • signAt n • z := by
  have a : ∀ J ∈ I.powersetCard k, solvedLow n y z J =
      (if k=0 then y else 0) - signAt k • signAt n • z := by
    intro J u
    simp only [solvedLow, ← card_eq_zero,(mem_powersetCard.mp u).2]
  rw [sum_congr rfl a,sum_const,card_powersetCard,smul_sub]
  congr 1
  · split <;> simp_all
  · rw [mul_comm, mul_smul]
    simp

theorem sum_cold (n : ℕ) (I : Mask) (e : ℕ) (h : I.card=e+1) (y z : G) :
    lowSum n (solvedLow n y z) I = y - e.choose n • z := by
  unfold lowSum
  simp_rw [sum_level,h,sum_sub_distrib, ← sum_smul]
  simp only [signAt,alternating, sum_ite_eq', mem_range, Nat.succ_pos,ite_true]
  rw [mul_comm, mul_smul, ← mul_smul ((-1:ℤ)^n),← mul_pow]
  simp

theorem cold_reading {d : ℕ} {Y : Mask} (v : Y ∈ layer (2*(n+1)) d) (c : d < n+1)
    (A : Mask → G) (y z : G)
    (s : ∀ I : Mask, I ⊆ range (2*(n+1)) → I.card ≤ n → A I = solvedLow n y z I) :
    lowSum n A (range (2*(n+1)) \ Y) = heavyTail n y z d := by
  obtain ⟨u,k⟩ := mem_powersetCard.mp v
  have e : (range (2*(n+1)) \ Y).card = (2*(n+1)-d-1)+1 := by
    rw [card_sdiff_of_subset u,card_range,k]
    omega
  rw [heavyTail,← omitted n d c.le,← sum_cold n _ _ e]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  apply sum_congr rfl
  intro I hi
  obtain ⟨p,t⟩ := mem_powersetCard.mp hi
  exact s I (p.trans sdiff_subset) (by omega)

/-- Any column statistic carried only on the upper rows survives the first
    elimination. The empty light coefficient is arbitrary and fixes z uniquely. -/
theorem weighted_equations (n : ℕ) (A X : Mask → G) (y : G) (stat : ℕ → G) :
    let z := signAt n • (y-A ∅)
    let f := fun d => heavyTail n y z d + stat d
    original n A X y stat ↔
    (∀ I : Mask, I ⊆ range (2*(n+1)) → I.card ≤ n → A I = solvedLow n y z I) ∧
    pivots (n+1) (moment (2*(n+1)) (n+1) X) f ∧
    reduced (n+1) (moment (2*(n+1)) (n+1) X ∅) f := by
  dsimp only
  rw [original,solve_heavy A y _ (solve_constant n y (A ∅)).symm,← pivot_iff]
  apply and_congr_right
  intro h
  refine forall_congr' (fun d => imp_congr_right (fun _ => imp_congr_right (fun c =>
    forall_congr' (fun Y => forall_congr' (fun v => ?_)))))
  rw [cold_reading v c A _ _ h,ordinary,(mem_powersetCard.mp v).2]

theorem full_cut (b : 3 ≤ n) (A X : Mask → G) (y : G) :
    let z := signAt n • (y-A ∅)
    let M := moment (2*(n+1)) (n+1) X
    original n A X y (fun _ => 0) ↔
    (∀ I : Mask, I ⊆ range (2*(n+1)) → I.card ≤ n → A I = solvedLow n y z I) ∧
    pivots (n+1) M (heavyTail n y z) ∧ content (n+1) • M ∅ = 0 ∧
    content (n+1) • (y-z) = 0 ∧ (content (n+1)*eps n) • z = 0 := by
  dsimp only
  simp only [weighted_equations,add_zero,bridge,smith_layers b]
end SmithLayers
