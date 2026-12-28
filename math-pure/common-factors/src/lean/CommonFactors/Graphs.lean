module

public import CommonFactors.Rank

@[expose] public section
noncomputable section
namespace CommonFactors

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- Two column memberships with the same upper kernel can be tested separately. -/
theorem split_kernel (T F P Q : L)
    (split : F = (F ⊓ T) ⊔ (F ⊓ Q))
    (left : F ⊓ T ≤ P) (right : F ⊓ Q ≤ P) : F ≤ P := by
  simpa only [← split] using sup_le left right

/-- On complementary sectors a lower bound on each piece exhausts a rank. -/
theorem sector_exact (L₁ L₂ R₁ R₂ : L)
    (h₁ : L₁ ≤ R₁) (h₂ : L₂ ≤ R₂)
    (mass : val L₁ + val L₂ = val R₁ + val R₂) : L₁ = R₁ ∧ L₂ = R₂ := by
  constructor
  · by_contra hn
    linarith [strict (lt_of_le_of_ne h₁ hn), strict.monotone h₂]
  · by_contra hn
    linarith [strict (lt_of_le_of_ne h₂ hn), strict.monotone h₁]

theorem onto (F B : L) (r : ℝ) (range : F ≤ B) (hf : val F = r)
    (hb : val B = r) : F = B := by
  by_contra hn
  linarith [strict (lt_of_le_of_ne range hn)]

/-- A query that splits each occupied summand counts both parts. -/
theorem disjoint_reading (A B X : L) (disjoint : A ⊓ B = ⊥)
    (splits : (A ⊔ B) ⊓ X = (A ⊓ X) ⊔ (B ⊓ X)) :
    val ((A ⊔ B) ⊓ X) = val (A ⊓ X) + val (B ⊓ X) := by
  have k : (A ⊓ X) ⊓ (B ⊓ X) ≤ A ⊓ B := inf_le_inf inf_le_left inf_le_left
  rw [disjoint] at k
  have h := val_sup_add_val_inf (A ⊓ X) (B ⊓ X)
  rw [le_bot_iff.mp k,CompleteRankLattice.val_bot,add_zero] at h
  rw [splits,h]

def share (w : ℝ) : ℝ := 1 - w / 2

def amount (p w r : ℝ) : ℝ := share w * (p*r) + (p/2)*(w*r)

def reading (w r : ℝ) : ℝ := share w * r + r^2/2

theorem dilute (p w r : ℝ) : amount p w r = p*r := by
  unfold amount share
  ring

theorem endpoints (p w : ℝ) : amount p w 0 = 0 ∧ amount p w w = p*w := by
  simp [dilute]

theorem boundaries (w : ℝ) : reading w 0 = 0 ∧ reading w w = w := by
  unfold reading share
  constructor <;> ring

theorem miss (w r : ℝ) : r - reading w r = r*(w-r)/2 := by
  unfold reading share
  ring

theorem inside (w r : ℝ) (hr : 0 < r) (hw : r < w) : reading w r < r := by
  have pos : 0 < r*(w-r)/2 := half_pos (mul_pos hr (sub_pos.mpr hw))
  linarith [miss w r]

theorem band (p b r d : ℝ) (strictBand : d < b*r) :
    b*r+(p-b)*r = p*r ∧ d+(p-b)*r < p*r := by
  constructor <;> linarith

theorem first_gap (a u : ℝ) (hu : 0 < u) (h : u < a) : u^2/a < u := by
  apply (div_lt_iff₀ (hu.trans h)).mpr
  nlinarith

theorem graph_width (n : ℕ) :
    (3+3+2+2+4)*n+2 = 14*n+2 ∧ (14+1+5)*n+3 = 20*n+3 := by
  constructor <;> rfl

end CommonFactors
