module

public import FourChannels.Test

@[expose] public section
noncomputable section

namespace FourChannels

variable {d : ℕ} {T : Table (Fin d)} {δ ε : ℝ}

theorem stable_patterns (hd : 2 ≤ d) (h : Channel T) (hε : 0 ≤ ε)
    (he : ε ≤ allowance d (depth d)) (hp : AllPatterns T ε) :
    Near T ((d : ℝ) * radius d (depth d) ε) := by
  let r := radius d (depth d) ε
  have b : Margins (floorScale (Fintype.card (Fin d))) r ε (depth d) := by
    rw [Fintype.card_fin]
    exact margins hd (by unfold depth; split <;> simp) hε he
  have hc : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  have hm := b.trace_margin hc
  change Near T ((d : ℝ)*r)
  have e : (d : ℝ) * r = (Fintype.card (Fin d) : ℝ)*r := by simp
  rw [e]
  clear e
  rcases d with _|(_|(_|n))
  · omega
  · omega
  · have p := patterns_cube.mp hp
    have u := round_three h 0 b p
    have hn : (0 : Bit) ≠ 1 := by decide
    exact normalize h hc b.nonneg hn u (support_three h u b hm p hn rfl)
  · let z : Fin (n+3) := ⟨0,by omega⟩
    let w : Fin (n+3) := ⟨1,by omega⟩
    let v : Fin (n+3) := ⟨2,by omega⟩
    have hzw : z ≠ w := by simp [z,w]
    have hzv : z ≠ v := by simp [z,v]
    have hwv : w ≠ v := by simp [w,v]
    have p := patterns_square.mp hp
    have u := round_two h z b p
    exact normalize h hc b.nonneg hzw u (support_two h u b hm p hzw hzv hwv rfl)

theorem loss_nonneg (hd : 2 ≤ d) : 0 ≤ loss d := by
  unfold loss
  split
  · norm_num
  · exact sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega)))

theorem allowance_nonneg (d k : ℕ) : 0 ≤ allowance d k := by
  unfold allowance floorScale
  positivity

theorem zero_radius (d k : ℕ) : radius d k 0 = 0 := by simp [radius]

section
variable [NeZero d]

theorem stable_shift (hd : 2 ≤ d) (h : Channel T) (hδ : 0 ≤ δ)
    (he : loss d * δ ≤ allowance d (depth d)) (hp : ErrorAtTick T δ) :
    Near T ((d : ℝ) * radius d (depth d) (loss d * δ)) :=
  stable_patterns hd h (mul_nonneg (loss_nonneg hd) hδ) he (from_tick hd hδ hp)

theorem cyclic_iff_four (hd : 2 ≤ d) (h : Channel T) : Passes T ↔ Listed T := by
  constructor
  · intro e
    have v := stable_shift hd h (le_refl 0) (by rw [mul_zero]; exact allowance_nonneg _ _)
      (Covariant.exact e)
    simpa only [mul_zero, zero_radius, near_zero] using v
  · intro e
    exact e.universal _ (by unfold depth; split <;> decide) (tick d)

theorem cyclic_iff_all (hd : 2 ≤ d) (h : Channel T) :
    Passes T ↔ Universal T :=
  ⟨fun e => ((cyclic_iff_four hd h).mp e).universal,
    fun e => e _ (by unfold depth; split <;> decide) (tick d)⟩

/-- Map formulation. Complete positivity uses every ancillary dimension. -/
theorem matrix_test (hd : 2 ≤ d)
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hp : CP (entries Φ)) (ht : ∀ X, (Φ X).trace = X.trace) :
    (∀ X, operate (power (entries Φ) (depth d)) (act (tick d) X) =
      act (tick d) (operate (power (entries Φ) (depth d)) X)) ↔
    ∃ e, Φ = operate (standard (Fin d) e) := by
  have h : Channel (entries Φ) :=
    (channel_iff _).mpr ⟨hp,by rwa [operate_entries]⟩
  rw [← covariant_iff]
  change Passes (entries Φ) ↔ _
  rw [cyclic_iff_four hd h]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e,by rw [← he,operate_entries]⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e,entries_operate _⟩

end

variable {S : Table Bit} {η : ℝ}

theorem stable_swaps (h : Channel S) (h₁ : Defect S flip δ) (h₃ : Defect (cube S) edge η)
    (he : 20*(η+4*δ) ≤ allowance 2 3) :
    Near S (2 * radius 2 3 (20*(η+4*δ))) := by
  have hδ := (norm_nonneg _).trans (h₁ (.const 0))
  have hη := (norm_nonneg _).trans (h₃ (.const (0,0,0)))
  simpa [depth] using stable_patterns (d := 2) (le_refl 2) h
    (by linarith) he (patterns_cube.mpr (edge_error h h₁ h₃))

theorem two_swaps (h : Channel S) :
    Covariant S flip ∧ Covariant (cube S) edge ↔ Listed S := by
  constructor
  · rintro ⟨a,b⟩
    have p : 20*((0:ℝ)+4*0) ≤ allowance 2 3 := by simpa using allowance_nonneg 2 3
    simpa [zero_radius,near_zero] using stable_swaps h a.exact b.exact p
  · rintro ⟨e,rfl⟩
    refine ⟨standard_covariant _ _,?_⟩
    rw [← covariant_congr _ _ (triple Bit) (power_three _) edge,standard_power]
    exact standard_covariant _ _

end FourChannels
