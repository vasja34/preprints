module

public import CubicLifts.Lifting

/-! A local pairing, valid at every depth. It does not require square root counts. -/
@[expose] public section
namespace CubicLifts

open Finset
variable {R K : Type} [CommRing R] [Field K] {ρ : R →+* K}

/-- Divided difference along the line, including the diagonal. -/
def partner (c d X : R × R) (z : R) : R :=
  jet c d X + z * (bend d X + d.2^3*z)

theorem partner_back (c d X : R × R) (z : R) :
    partner c d (slide d X z) (-z) = partner c d X z := by
  unfold partner
  rw [jet_slide]
  simp only [slide,bend]
  ring

theorem partner_unique [Finite R] (hr : LocalMap ρ) {c d X : R × R}
    (hx : ordinary (pairMap ρ c) (pairMap ρ d) (pairMap ρ X)) :
    ∃! z, ρ z = 0 ∧ partner c d X z = 0 := by
  have h := zero_on_class ρ.toAddMonoidHom 0 (partner c d X)
  simp only [RingHom.toAddMonoidHom_eq_coe, map_zero] at h
  apply h
  · intro z hz
    change ρ z = 0 at hz
    simp [partner,hz,hx.1.2]
  · intro z w hz hw he
    change ρ z = 0 at hz
    change ρ w = 0 at hw
    have hu : IsUnit (bend d X + d.2^3*(z+w)) := hr.unit (by simpa [hz,hw] using hx.2)
    apply hu.mul_left_cancel
    unfold partner at he
    linear_combination he

variable [Fintype R] [DecidableEq R] [DecidableEq K]

def points (c d : R × R) (t : R) : Finset (R × R) :=
  univ.filter fun X => cubic c X = 0 ∧ phase d X = t

def profile (c d : R × R) (t : R) : ℕ := (points c d t).card

def part (ρ : R →+* K) (c d : R × R) (t : R) (P : K × K) : Finset (R × R) :=
  (points c d t).filter fun X => pairMap ρ X = P

@[simp] theorem mem_part {c d X : R × R} {t : R} {P : K × K} :
    X ∈ part ρ c d t P ↔ (cubic c X = 0 ∧ phase d X = t) ∧ pairMap ρ X = P := by
  simp [part,points]

theorem part_reduces {c d X : R × R} {t : R} {P : K × K}
    (hx : X ∈ part ρ c d t P) :
    cubic (pairMap ρ c) P = 0 ∧ phase (pairMap ρ d) P = ρ t := by
  obtain ⟨⟨hf,hg⟩,rfl⟩ := mem_part.mp hx
  rw [← map_cubic,← map_phase,hf,hg,map_zero]
  exact ⟨rfl,rfl⟩

theorem part_simple (hr : LocalMap ρ) {c d : R × R} {t : R} {P : K × K}
    (hn : jet (pairMap ρ c) (pairMap ρ d) P ≠ 0) :
    (part ρ c d t P).card =
    if cubic (pairMap ρ c) P = 0 ∧ phase (pairMap ρ d) P = ρ t then 1 else 0 := by
  split
  · next h =>
      obtain ⟨X,hX,hu⟩ := simple_lift hr h.1 h.2 hn
      refine card_eq_one.mpr ⟨X, ?_⟩
      ext Y
      rw [mem_part,mem_singleton]
      exact ⟨fun hy => hu Y ⟨hy.2,hy.1⟩, fun h => h.symm ▸ And.intro hX.2 hX.1⟩
  · next h => exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      (fun _ he => h (part_reduces he)))

theorem pair_even (hr : LocalMap ρ) {c d : R × R} {P : K × K} (t : R)
    (hd : primitive d) (hp : ordinary (pairMap ρ c) (pairMap ρ d) P) :
    (↑((part ρ c d t P).filter fun X => jet c d X ≠ 0).card : ZMod 2) = 0 := by
  let s := (part ρ c d t P).filter fun X => jet c d X ≠ 0
  have hs (X) (hx : X ∈ s) : ∃! z, ρ z = 0 ∧ partner c d X z = 0 :=
    partner_unique hr (by rw [(mem_part.mp (mem_filter.mp hx).1).2]; exact hp)
  let z (X) (hx : X ∈ s) := (hs X hx).choose
  have hz (X) (hx : X ∈ s) : ρ (z X hx) = 0 ∧ partner c d X (z X hx) = 0 :=
    (hs X hx).choose_spec.1
  have hne (X) (hx : X ∈ s) : z X hx ≠ 0 := by
    intro h
    apply (mem_filter.mp hx).2
    simpa [partner,h] using (hz X hx).2
  have hmem (X) (hx : X ∈ s) : slide d X (z X hx) ∈ s := by
    obtain ⟨⟨hf,ht⟩,hp'⟩ := mem_part.mp (mem_filter.mp hx).1
    obtain ⟨h₀,hg⟩ := hz X hx
    refine mem_filter.mpr ⟨mem_part.mpr ⟨⟨?_, (phase_slide ..).trans ht⟩,
      (map_slide_zero d X h₀).trans hp'⟩, ?_⟩
    · rw [cubic_slide,hf,show jet c d X + _ = 0 from hg,mul_zero,add_zero]
    · intro hj
      have hu := partner_unique (X := slide d X (z X hx)) (c := c) (d := d) hr
        (by rw [map_slide_zero _ _ h₀,hp']; exact hp)
      have he := hu.unique (y₁ := -z X hx) (y₂ := 0)
        ⟨by rw [map_neg,h₀,neg_zero], (partner_back ..).trans hg⟩
        ⟨map_zero _, by simp [partner,hj]⟩
      exact hne X hx (neg_eq_zero.mp he)
  change (s.card : ZMod 2) = 0
  rw [← Nat.smul_one_eq_cast, ← sum_const]
  apply sum_involution (fun X hx => slide d X (z X hx)) (fun _ _ => by decide) _ hmem
  · intro X hx
    have he : z (slide d X (z X hx)) (hmem X hx) = -z X hx :=
      (hs _ (hmem X hx)).unique (hz _ (hmem X hx)) ⟨by rw [map_neg,(hz X hx).1,neg_zero],
        (partner_back ..).trans (hz X hx).2⟩
    rw [he,slide_back]
  · intro X hx _ he
    exact hne X hx (slide_inj hd X (he.trans (slide_zero d X).symm))

theorem part_parity (hr : LocalMap ρ) {c d Z : R × R} {P : K × K} (t : R)
    (h₂ : (2:K) ≠ 0) (hs : smooth (pairMap ρ c)) (hd : primitive d)
    (hp : ordinary (pairMap ρ c) (pairMap ρ d) P)
    (hZ : pairMap ρ Z = P ∧ contact c d Z) :
    ((part ρ c d t P).card : ZMod 2) = if phase d Z = t then 1 else 0 := by
  rw [← card_filter_add_card_filter_not (s := part ρ c d t P) (fun X => jet c d X = 0),
    Nat.cast_add, pair_even hr t hd hp,add_zero]
  have he : (part ρ c d t P).filter (fun X => jet c d X = 0) =
      if phase d Z = t then {Z} else ∅ := by
    ext X
    rw [mem_filter,mem_part]
    constructor
    · rintro ⟨⟨⟨hf,ht⟩,hr'⟩,hj⟩
      have he := (critical_lift hr h₂ hs hd hp).unique ⟨hr',hf,hj⟩ hZ
      subst X
      simp [ht]
    · split
      · next ht => intro hx; rw [mem_singleton.mp hx]; exact ⟨⟨⟨hZ.2.1,ht⟩,hZ.1⟩,hZ.2.2⟩
      · simp
  rw [he]
  split <;> simp

end CubicLifts
