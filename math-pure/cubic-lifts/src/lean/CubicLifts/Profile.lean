module

public import CubicLifts.Parity

/-! Counts outside one ordinary contact contribute only a common background. -/
@[expose] public section
namespace CubicLifts

open Finset
variable {R K : Type} [CommRing R] [Field K] {ρ : R →+* K}
  [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]

theorem split_profile (ρ : R →+* K) (c d : R × R) (t : R) :
    profile c d t = ∑ P, (part ρ c d t P).card :=
  card_eq_sum_card_fiberwise (f := pairMap ρ) (fun _ _ => mem_univ _)

omit [Fintype K] in
theorem simple_background (hr : LocalMap ρ) {c d : R × R} {P Q : K × K}
    (hd : primitive d) (hp : ordinary (pairMap ρ c) (pairMap ρ d) P)
    (hne : Q ≠ P) {t w : R} (ht : ρ t = phase (pairMap ρ d) P)
    (hw : ρ w = phase (pairMap ρ d) P) :
    (part ρ c d t Q).card = (part ρ c d w Q).card := by
  by_cases hj : jet (pairMap ρ c) (pairMap ρ d) Q = 0
  · have h (v : R) (hv : ρ v = phase (pairMap ρ d) P) : part ρ c d v Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hf,he⟩ := part_reduces hx
      exact hne (unique_contact (prim_reduce ρ hd) hp ⟨hf,hj⟩ (he.trans hv).symm).symm
    rw [h t ht,h w hw]
  · rw [part_simple hr hj,part_simple hr hj,ht,hw]

/-- Uniform parity formula on a whole residue class, including the odd-depth case. -/
theorem profile_parity (hr : LocalMap ρ) {c d Z : R × R} {P : K × K}
    (h₂ : (2:K) ≠ 0) (hs : smooth (pairMap ρ c)) (hd : primitive d)
    (hp : ordinary (pairMap ρ c) (pairMap ρ d) P)
    (hZ : pairMap ρ Z = P ∧ contact c d Z) :
    ∃ b : ZMod 2, ∀ t, ρ t = phase (pairMap ρ d) P →
      (profile c d t : ZMod 2) = b + if phase d Z = t then 1 else 0 := by
  let s := univ.erase P
  refine ⟨↑(∑ Q ∈ s, (part ρ c d (phase d Z) Q).card), ?_⟩
  intro t ht
  have hZ' : ρ (phase d Z) = phase (pairMap ρ d) P := by rw [map_phase,hZ.1]
  have he : ∑ Q ∈ s, (part ρ c d t Q).card = ∑ Q ∈ s, (part ρ c d (phase d Z) Q).card :=
    sum_congr rfl (fun _ h => simple_background hr hd hp (mem_erase.mp h).1 ht hZ')
  rw [split_profile ρ, ← sum_erase_add _ _ (mem_univ P), he, Nat.cast_add,
    part_parity hr t h₂ hs hd hp hZ]

/-- A perturbation that vanishes on the whole critical residue locus preserves
the exact profile, regardless of the multiplicities in that locus. -/
theorem profile_preserved (hr : LocalMap ρ) {c c' d : R × R}
    (hc : pairMap ρ c' = pairMap ρ c)
    (h : ∀ X, contact (pairMap ρ c) (pairMap ρ d) (pairMap ρ X) →
      cubic c X = cubic c' X) : profile c d = profile c' d := by
  funext t
  rw [split_profile ρ,split_profile ρ]
  apply sum_congr rfl
  intro P _
  by_cases hj : jet (pairMap ρ c) (pairMap ρ d) P = 0
  · congr 1
    ext X
    rw [mem_part,mem_part]
    by_cases hx : pairMap ρ X = P
    · by_cases hf : cubic (pairMap ρ c) P = 0
      · rw [h X (by rw [hx]; exact ⟨hf,hj⟩)]
      · have h₁ : cubic c X ≠ 0 := by
          intro hh; apply hf; rw [← hx, ← map_cubic, hh, map_zero]
        have h₂ : cubic c' X ≠ 0 := by
          intro hh; apply hf; rw [← hc, ← hx, ← map_cubic, hh, map_zero]
        simp [h₁,h₂]
    · simp [hx]
  · rw [part_simple hr hj, part_simple hr (c := c') (by rw [hc]; exact hj),hc]

end CubicLifts
