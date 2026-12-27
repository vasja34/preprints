-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.SubmoduleCompletion

@[expose] public section

namespace hPowIdentitySumsOverCutAndInteriorCoordinates
open Finset MulUnusedSectionVarsTheory


open Classical
noncomputable section

structure RealDepData (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : RealDepData W z}

def RealDepData.logHeightLeFinrankPreLam (Γ : RealDepData W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def RealDepData.up (Γ : RealDepData W z) (c : ℕ) : RealDepData W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.logHeightLeFinrankPreLam c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma sub_in_proof_enc_le_add_left (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma range_polynomial_identity_le (h : c ≤ c') : Γ.logHeightLeFinrankPreLam c ≤ Γ.logHeightLeFinrankPreLam c' := Nat.mul_le_mul (sub_in_proof_enc_le_add_left h) (by have := pow_bound_in_proof_inst_fintype_priority (z := z) h; omega)
lemma pow_bound_in_proof_enc_le_add_left : z ^ c ≤ Γ.logHeightLeFinrankPreLam c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma mul_le_add_enc_le_add_left (n) : n * Γ.logHeightLeFinrankPreLam c ≤ Γ.logHeightLeFinrankPreLam (n + c) := by
  unfold RealDepData.logHeightLeFinrankPreLam; rw [pow_add 2, mul_assoc]
  have := pow_bound_in_proof_inst_fintype_priority (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma add_bound_enc_le_add_left {a b} (h : a ≤ Γ.logHeightLeFinrankPreLam c) (h' : b ≤ Γ.logHeightLeFinrankPreLam c') : a + b ≤ Γ.logHeightLeFinrankPreLam (2 + (c + c')) := by
  have := range_polynomial_identity_le (Γ := Γ) (c.le_add_right c'); have := range_polynomial_identity_le (Γ := Γ) (c'.le_add_left c)
  have := mul_le_add_enc_le_add_left (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {carrierEncLeAddLeft : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (carrierEncLeAddLeft → O → W) → E} {SubmoduleParSubalgebraMatrixBindData : (carrierEncLeAddLeft ⊕ R → O → W) → (X → Λ → W) → E}

end
end hPowIdentitySumsOverCutAndInteriorCoordinates
