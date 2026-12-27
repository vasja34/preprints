module

public import History.Search
public import History.Protocol
public import History.Census

@[expose] public section

namespace History
noncomputable section
open Row
variable {E : Type} [Lattice E] [OrderTop E] {d : Measure E}

/-- Transport the zero meet while keeping the backward path fixed. -/
theorem transport_zero (R X Z : E) (g : E → E) (pres : ∀ s t, d.d (g s ⊓ g t) = d.d (s ⊓ t))
    (fixed : g R = R) (shrinks : Z ≤ g X) (opp : d.d (R ⊓ X) = 0) :
    d.d (R ⊓ Z) = 0 := by
  have h := pres R X
  rw [fixed, opp] at h
  exact le_antisymm ((d.mono (inf_le_inf_left _ shrinks)).trans_eq h) (d.positive _)

/-- A shear changes the first bit while preserving both spectator bits. -/
def shear (z : Bool → Bool → Bool) (w : Bool × Bool × Bool) :=
  (w.1 ^^ z w.2.1 w.2.2, w.2)

theorem involution (z : Bool → Bool → Bool) (w : Bool × Bool × Bool) :
    shear z (shear z w) = w ∧ (shear z w).2 = w.2 := by
  simp [shear]

theorem relabel (x y w : Bool) :
    ((x ^^ (y ^^ w)) ^^ w) = (x ^^ y) ∧ ((x ^^ y) = (x ^^ w) ↔ y = w) := by
  cases x <;> cases y <;> cases w <;> decide

theorem controls (p : ℝ) (b : ℝ) :
    ((1:ℝ)/2 - 3*((1/2)^2/2) = 1/8) ∧
    (p^2 - p^3 < 1/24 ↔ (1/8 + p^2 < 1/6 + p^3)) ∧
    ((1:ℝ)/8 < b - 3*b^2/2 ↔ 1/6 < b ∧ b < 1/2) := by
  refine ⟨by norm_num, by constructor <;> intro h <;> linarith, ?_⟩
  constructor
  · intro h
    constructor
    · by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1/2-b by linarith)]
    · by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ b-1/6 by linarith)]
  · rintro ⟨l,r⟩
    nlinarith [mul_pos (sub_pos.mpr l) (sub_pos.mpr r)]

theorem hidden_aggregate (C : Run d (1/2)) :
    read C 2 ⟨.xyz,2,1,1⟩ = 1 ∧ read C 2 ⟨.xyz,2,2,2⟩ = 2 ∧
    read C 2 ⟨.xyz,2,3,3⟩ = 3 ∧ read C 2 ⟨.xyz,2,4,4⟩ = 4 ∧
    read C 2 ⟨.xyz,2,5,5⟩ = 3 := by
  have step (i : ℕ) (hi : i ≤ 5) :=
    reading C (a := ⟨.xyz,2,i,i⟩) (h := 2) (by simp [valid, rows, hi])
  rw [step 1 (by decide),step 2 (by decide),step 3 (by decide),
      step 4 (by decide),step 5 (by decide)]
  simp only [anchor]
  norm_num [missing, active, rows, C.cuts.single, q, meet, d.unit]

theorem hand_pair (S : Baseline d) :
    read S.A 2 (key 2) = 7/8 ∧ read S.B 2 (key 2) ≤ 5/6 := by
  rw [key_value _ (by decide), key_value _ (by decide), independent _ S.chart]
  norm_num
  linarith [parity _ S.cmp]

theorem hand_later (S : Baseline d) :
    read S.A 3 (key 3) = 11/8 ∧ read S.B 3 (key 3) ≤ 4/3 := by
  rw [key_value _ (by decide), key_value _ (by decide), independent _ S.chart]
  norm_num
  linarith [parity _ S.cmp]

theorem hand_ranges (S : Baseline d) (T : Pair d (1/8)) :
    259/1536 ≤ 2 - pool S T true true 2 (key 2) ∧
    2 - pool S T true true 2 (key 2) ≤ 387/1536 ∧
    192/1536 ≤ 2 - pool S T false true 2 (key 2) ∧
    2 - pool S T false true 2 (key 2) ≤ 216/1536 := by
  obtain ⟨a,b,c,e⟩ := pooled_bounds S T (h := 2) (by decide)
  norm_num at *
  exact ⟨a,b,c,e⟩

theorem hand_gap : (259:ℝ)/1536 - 216/1536 = 43/1536 ∧
    (216:ℝ)/1536 + 43/3072 = 475/3072 ∧ (259:ℝ)/1536 - 43/3072 = 475/3072 := by
  norm_num

theorem hand_counts : (census 2).length = 204 ∧ 2 * (census 2).length = 408 ∧
    2 * (census 3).length = 612 := by norm_num [card]

theorem hand_budget : 2^2 < (5:ℕ) ∧ 5 ≤ (2:ℕ)^3 ∧ 1 ≤ (2:ℕ)^0 := by decide

theorem hand_scale : decodable (1/8) 0 2 ∧ ¬decodable (1/4) 0 2 ∧
    ¬decodable (1/8) (43/3072) 2 := by
  rw [scale_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      scale_iff (p := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      scale_iff (p := 1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [residualCap]

theorem hand_search : locatable (1/8) 0 2 5 3 ∧ ¬locatable (1/8) 0 2 5 2 ∧
    ¬locatable (1/8) (43/3072) 2 5 100 := by
  simp only [search_iff (p := 1/8) (h := 2) (n := 5) (e := 0) (by norm_num)
      (by norm_num) le_rfl le_rfl (by norm_num),
    search_iff (p := 1/8) (h := 2) (n := 5) (e := 43/3072)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)]
  norm_num [residualCap]

end
end History
