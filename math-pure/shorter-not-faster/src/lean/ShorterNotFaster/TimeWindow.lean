module

public import Init

/-!
# Two monotone branches on a finite time interval

Formalizes monotone Boolean return trajectories on levels `0 .. L`:
* Every rising branch admits a unique step cut `a ≤ L + 1` (`has_cut`)
* Two rising branches disagree on the exact half-open window `[min a b, max a b)` (`monotone_window`)
* Directed scanning from any starting level `k ∈ [0, L]` (up from `00`, down from `11`) is sound and complete (`guided_scan`, `guided_cuts`)
* Any postprocessing score agreeing pointwise on visited ticks preserves the first hit (`score_preserves_first`, `score_guided`)
-/

@[expose] public section

namespace ShorterNotFaster

abbrev Branch := Nat → Bool

def Rising (L : Nat) (f : Branch) : Prop :=
  ∀ i j, i ≤ j → j ≤ L → f i = true → f j = true

def step (a : Nat) (j : Nat) : Bool := decide (a ≤ j)

def windowHit (f g : Branch) (j : Nat) : Bool := decide (f j ≠ g j)

theorem step_rising (a L : Nat) : Rising L (step a) := by
  intro i j hij _ hi
  simp [step] at hi ⊢
  omega

theorem step_absent {L j : Nat} (hj : j ≤ L) : step (L + 1) j = false := by
  simp [step]
  omega

/-- Every monotone Boolean branch on `[0, L]` equals a step function with cut `a ≤ L + 1`. -/
theorem has_cut {L : Nat} {f : Branch} (h : Rising L f) :
    ∃ a, a ≤ L + 1 ∧ ∀ j, j ≤ L → f j = step a j := by
  induction L with
  | zero =>
    cases h0 : f 0 with
    | false =>
      refine ⟨1, by decide, ?_⟩
      intro j hj
      have he : j = 0 := by omega
      simp [he, h0, step]
    | true =>
      refine ⟨0, by decide, ?_⟩
      intro j hj
      have he : j = 0 := by omega
      simp [he, h0, step]
  | succ n ih =>
    cases hn : f (n + 1) with
    | false =>
      refine ⟨n + 2, by omega, ?_⟩
      intro j hj
      rw [step_absent hj]
      cases he : f j with
      | false => rfl
      | true =>
        have ht := h j (n + 1) hj (by omega) he
        simp [hn] at ht
    | true =>
      have h' : Rising n f := fun i j hij hj => h i j hij (by omega)
      obtain ⟨a, ha, fit⟩ := ih h'
      refine ⟨a, by omega, ?_⟩
      intro j hj
      by_cases low : j ≤ n
      · exact fit j low
      · have htop : j = n + 1 := by omega
        simp [htop, hn, step, ha]

theorem window_hit_iff {f g : Branch} {j : Nat} :
    windowHit f g j = true ↔ f j ≠ g j := by
  simp [windowHit]

theorem window_between (a b j : Nat) :
    windowHit (step a) (step b) j = true ↔ min a b ≤ j ∧ j < max a b := by
  rw [window_hit_iff]
  by_cases ha : a ≤ j <;> by_cases hb : b ≤ j <;>
    simp [step, ha, hb] <;> omega

theorem monotone_window {L : Nat} {f g : Branch} (hf : Rising L f) (hg : Rising L g) :
    ∃ a b, a ≤ L + 1 ∧ b ≤ L + 1 ∧ ∀ j, j ≤ L →
      (windowHit f g j = true ↔ min a b ≤ j ∧ j < max a b) := by
  obtain ⟨a, ha, hfa⟩ := has_cut hf
  obtain ⟨b, hb, hgb⟩ := has_cut hg
  refine ⟨a, b, ha, hb, ?_⟩
  intro j hj
  rw [window_hit_iff, hfa j hj, hgb j hj, ← window_hit_iff]
  exact window_between a b j

theorem window_simultaneous (a j : Nat) : windowHit (step a) (step a) j = false := by
  simp [windowHit]

theorem cut_criterion {a b L : Nat} (ha : a ≤ L + 1) (hb : b ≤ L + 1) :
    (∃ j, j ≤ L ∧ windowHit (step a) (step b) j = true) ↔ a ≠ b := by
  constructor
  · rintro ⟨j, _, hh⟩
    rw [window_between] at hh
    omega
  · intro h
    exact ⟨min a b, by omega, by rw [window_between]; omega⟩

/-- All levels up to an observed double zero can be discarded. -/
theorem no_earlier {L k j : Nat} {f g : Branch} (hf : Rising L f) (hg : Rising L g)
    (hk : k ≤ L) (hjk : j ≤ k) (h0 : f k = false) (h1 : g k = false) :
    windowHit f g j = false := by
  have f0 : f j = false := by
    cases h : f j with
    | false => rfl
    | true =>
      have ht := hf j k hjk hk h
      simp [h0] at ht
  have g0 : g j = false := by
    cases h : g j with
    | false => rfl
    | true =>
      have ht := hg j k hjk hk h
      simp [h1] at ht
  simp [windowHit, f0, g0]

/-- All levels after an observed double one can be discarded. -/
theorem no_later {L k j : Nat} {f g : Branch} (hf : Rising L f) (hg : Rising L g)
    (hj : j ≤ L) (hkj : k ≤ j) (h0 : f k = true) (h1 : g k = true) :
    windowHit f g j = false := by
  simp [windowHit, hf k j hkj hj h0, hg k j hkj hj h1]

/-- Directed scan order from level `k`: stop on a hit, scan down from `11`, scan up from `00`. -/
def visits (L k : Nat) (f g : Branch) : List Nat :=
  if windowHit f g k then [k]
  else if f k then k :: (List.range k).reverse
  else k :: (List.range (L + 1)).filter (fun j => decide (k < j))

theorem visits_bounded {L k j : Nat} {f g : Branch} (hk : k ≤ L)
    (hm : j ∈ visits L k f g) : j ≤ L := by
  unfold visits at hm
  split at hm
  · simp at hm; omega
  · split at hm <;> simp [List.mem_range] at hm <;> omega

/-- Soundness and completeness of the directed scan from any starting level `k ≤ L`. -/
theorem guided_scan {L k : Nat} {f g : Branch} (hf : Rising L f) (hg : Rising L g)
    (hk : k ≤ L) :
    ((visits L k f g).find? (windowHit f g)).isSome = true ↔
    ∃ j, j ≤ L ∧ windowHit f g j = true := by
  rw [List.find?_isSome]
  constructor
  · rintro ⟨j, hm, hh⟩
    exact ⟨j, visits_bounded hk hm, hh⟩
  · rintro ⟨j, hj, hh⟩
    by_cases diff : f k ≠ g k
    · exact ⟨k, by simp [visits, windowHit, diff], window_hit_iff.mpr diff⟩
    have eq : f k = g k := Decidable.byContradiction diff
    cases h : f k with
    | true =>
      have he : g k = true := eq.symm.trans h
      have lt : j < k := by
        by_cases hkj : k ≤ j
        · have bad := no_later hf hg hj hkj h he
          simp [hh] at bad
        · omega
      exact ⟨j, by simp [visits, windowHit, h, he, List.mem_range, lt], hh⟩
    | false =>
      have he : g k = false := eq.symm.trans h
      have lt : k < j := by
        by_cases hjk : j ≤ k
        · have bad := no_earlier hf hg hk hjk h he
          simp [hh] at bad
        · omega
      exact ⟨j, by simp [visits, windowHit, h, he, List.mem_range, lt, hj, Nat.lt_succ_iff], hh⟩

theorem guided_cuts {a b L k : Nat} (ha : a ≤ L + 1) (hb : b ≤ L + 1) (hk : k ≤ L) :
    ((visits L k (step a) (step b)).find? (windowHit (step a) (step b))).isSome = true ↔
      a ≠ b :=
  (guided_scan (step_rising a L) (step_rising b L) hk).trans (cut_criterion ha hb)

/-- Any postprocessed score agreeing pointwise on visited ticks returns the exact same first hit. -/
theorem score_preserves_first {S : Type} (score : Nat → S) (accept : S → Bool)
    (f g : Branch) (xs : List Nat)
    (agree : ∀ j, j ∈ xs → accept (score j) = windowHit f g j) :
    xs.find? (fun j => accept (score j)) = xs.find? (windowHit f g) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have h := agree j (by simp)
    have htail := ih (fun i hi => agree i (by simp [hi]))
    simp [List.find?, h, htail]

theorem score_guided {S : Type} {L k : Nat} {f g : Branch} (hf : Rising L f)
    (hg : Rising L g) (hk : k ≤ L) (score : Nat → S) (accept : S → Bool)
    (agree : ∀ j, j ≤ L → accept (score j) = windowHit f g j) :
    ((visits L k f g).find? (fun j => accept (score j))).isSome = true ↔
    ∃ j, j ≤ L ∧ windowHit f g j = true := by
  rw [score_preserves_first score accept f g _ (fun j hj => agree j (visits_bounded hk hj))]
  exact guided_scan hf hg hk

end ShorterNotFaster
