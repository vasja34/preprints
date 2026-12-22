module

public import UnaryHeights.Finite.Estimate

@[expose] public section

/-! Query budget, including the zero-coordinate case. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework RankComparison

variable {i : Type} [Fintype i]

theorem peel_width (d : ℕ) [DecidableEq i] (e : i ≃ Fin d) (x : Word i) :
    ∀ u ∈ peel d e x, u.width = x.width := by
  induction d generalizing i with
  | zero => simp [peel]
  | succ d ih =>
    intro u m
    rw [peel] at m
    rcases List.mem_cons.mp m with rfl|h
    · simp [Word.lastWord, Word.width, abs_of_nonneg x.width_nonneg]
    · rw [ih _ _ u h]
      simp [Word.restWord, Word.width, abs_of_nonneg x.width_nonneg]

theorem flag_width (x : Word i) : ∀ u ∈ flag x, u.width = x.width := by
  classical
  exact peel_width _ _ _

theorem seed_width (n : ℕ) (e : Form i) :
    ∀ u ∈ seedPartners n e, u.width = n := by
  induction e with
  | gen | bot => simp [seedPartners]
  | inf x y a b | sup x y a b =>
    intro u h
    simp only [seedPartners, List.mem_append] at h
    rcases h with (h|h)|h
    · have r := flag_width _ _ h
      exact r
    · exact a u h
    · exact b u h
  | map t x a | comap t x a =>
    intro u h
    simp only [seedPartners, List.mem_append] at h
    rcases h with h|h
    · have r := flag_width _ _ h
      exact r
    · exact a u h

theorem partners_width (x : Word i) :
    ∀ u ∈ partners x, u.width ≤ x.width := by
  induction x with
  | base => simp [partners]
  | seed n e => exact fun u h => le_of_eq (seed_width n e u h)
  | move q x a => exact fun u h => (a u h).trans (le_add_of_nonneg_right (abs_nonneg _))
  | add t x y a b | cut t x y a b =>
    intro u h
    simp only [partners, List.mem_append] at h
    rcases h with (h|h)|h
    · have r := flag_width _ _ h
      exact r.le
    · exact (a u h).trans (le_max_left _ _)
    · exact (b u h).trans (le_max_right _ _)

theorem radius_bound {S : List Unary} {q : ℚ} (h : ∀ u ∈ S, u.width ≤ q) :
    radius S ≤ ⌈q⌉₊ := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons u L ih =>
    exact max_le (Nat.ceil_mono (h u List.mem_cons_self))
      (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem batch_bound (x : Word i) : radius (batch x) ≤ ⌈x.width⌉₊ := by
  apply radius_bound
  intro u m
  rcases List.mem_append.mp m with h|h
  · exact le_of_eq (flag_width x u h)
  · exact partners_width x u h

theorem batch_exact (x : Word i) (h : 0 < Fintype.card i) :
    radius (batch x) = ⌈x.width⌉₊ := by
  apply le_antisymm (batch_bound x)
  have a : 0 < (flag x).length := (flag_count x).symm ▸ h
  unfold batch
  cases z : flag x with
  | nil => simp [z] at a
  | cons u l =>
    rw [List.cons_append, radius, flag_width x u (by simp [z])]
    exact le_max_left _ _

theorem accuracy {A B : ArithmeticGaussianGeometry} {p : Nat.Primes}
    {ε : ℝ} (x : Word i) {k : ℕ} (hk : 0 < k)
    (large : (max (Fintype.card i) (partners x).length : ℕ) ≤ ε * (k : ℝ))
    (g : GridTransfer A B p (batch x) (radius (batch x)) k) :
    |x.height A p - x.height B p| ≤ ε := by
  obtain ⟨l,r⟩ := finite_default x hk g
  rw [Nat.cast_max, max_le_iff] at large
  have t : (0 : ℝ) < k := by exact_mod_cast hk
  rw [neg_div] at l
  exact abs_le.mpr ⟨(neg_le_neg ((div_le_iff₀ t).mpr large.2)).trans l,
    r.trans ((div_le_iff₀ t).mpr large.1)⟩

end HeightTest
