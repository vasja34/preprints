module

public import UnaryHeights.Observations.Examples

@[expose] public section

noncomputable section
namespace BeyondFixedMarks.Menus
open ArithmeticProofFramework HeightTest HeightTest.Depth
open scoped ENNReal

variable {s t : Profile} {p : Nat.Primes}

theorem threshold {n : ℤ} (hn : n ≠ 0) (lt : s p < t p) :
    audit (model s) p n = audit (model t) p n ↔ padicValInt p.val n ≤ s p := by
  rw [formula _ _ hn,formula _ _ hn]
  constructor
  · intro h
    have a : min (padicValInt p.val n) (s p) = min (padicValInt p.val n) (t p) :=
      Nat.cast_injective (R := ℝ≥0∞) (congrArg Prod.fst h)
    omega
  · intro h
    rw [min_eq_left h,min_eq_left (h.trans lt.le)]

theorem first_power (lt : s p < t p) (k : ℕ) :
    audit (model s) p ((p.val ^ k : ℕ) : ℤ) = audit (model t) p ((p.val ^ k : ℕ) : ℤ)
      ↔ k ≤ s p := by
  let _ : Fact p.val.Prime := ⟨p.2⟩
  rw [threshold (Int.natCast_ne_zero.mpr (pow_ne_zero _ p.2.ne_zero)) lt,
    padicValInt.of_nat,Nat.multiplicity_prime_pow]

def ceiling (F : Nat.Primes → Finset ℤ) : Profile := fun p => (F p).sup (padicValInt p.val)

theorem menu (F : Nat.Primes → Finset ℤ) (p : Nat.Primes) (s t : Profile)
    {n : ℤ} (m : n ∈ F p) (h : n ≠ 0) :
    audit (model (above (ceiling F) s)) p n = audit (model (above (ceiling F) t)) p n :=
  Depth.bounded _ _ _ _ h ((Finset.le_sup m).trans (Nat.le_succ _))

theorem boundary (b : Profile) (p : Nat.Primes) (k : ℕ) :
    audit (model (above b (fun _ => 0))) p ((p.val ^ k : ℕ) : ℤ) =
      audit (model (above b (fun _ => 1))) p ((p.val ^ k : ℕ) : ℤ) ↔ k < b p + 2 := by
  rw [first_power (by simp [above])]
  simp only [above]
  omega

def CompleteMenu (p : Nat.Primes) (F : Set ℤ) : Prop :=
  ∀ s t : Profile, (∀ n ∈ F, n ≠ 0 → audit (model s) p n = audit (model t) p n) → s p = t p

theorem complete_iff (p : Nat.Primes) (F : Set ℤ) :
    CompleteMenu p F ↔ ∀ b : ℕ, ∃ n ∈ F, n ≠ 0 ∧ b < padicValInt p.val n := by
  constructor
  · intro h b
    by_contra! g
    exact (Nat.ne_of_lt (Nat.lt_succ_self b))
      (h (fun _ => b) (fun _ => b+1) fun n m ne =>
        (threshold ne (Nat.lt_succ_self _)).mpr (g n m ne))
  · intro h s t a
    rcases lt_trichotomy (s p) (t p) with l|e|g
    · obtain ⟨n,m,ne,v⟩ := h (s p)
      exact False.elim (v.not_ge ((threshold ne l).mp (a n m ne)))
    · exact e
    · obtain ⟨n,m,ne,v⟩ := h (t p)
      exact False.elim (v.not_ge ((threshold ne g).mp (a n m ne).symm))

/-- A deterministic protocol which terminates on every answer path. -/
inductive Protocol where
  | stop (out : ℕ)
  | ask (n : ℤ) (nonzero : n ≠ 0) (next : (ℝ≥0∞ × ℝ≥0∞) → Protocol)

def run (f : ℤ → ℝ≥0∞ × ℝ≥0∞) : Protocol → List (ℤ × ℝ≥0∞ × ℝ≥0∞) × ℕ
  | .stop out => ([],out)
  | .ask n _ next => let z := run f (next (f n)); ((n,f n) :: z.1,z.2)

def unrestricted (p : Nat.Primes) (n : ℤ) : ℝ≥0∞ × ℝ≥0∞ :=
  (↑(padicValInt p.val n),↑(padicValInt p.val n))

theorem stable (p : Nat.Primes) (a : Protocol) :
    ∃ b : ℕ, ∀ s : Profile, b ≤ s p → run (audit (model s) p) a = run (unrestricted p) a := by
  induction a with
  | stop _ => exact ⟨0,fun _ _ => rfl⟩
  | ask n ne next ih =>
    obtain ⟨b,h⟩ := ih (unrestricted p n)
    refine ⟨max b (padicValInt p.val n),fun s hs => ?_⟩
    have e : audit (model s) p n = unrestricted p n := by
      rw [formula s p ne,min_eq_left (max_le_iff.mp hs).2]
      rfl
    rw [run,run,e,h s (max_le_iff.mp hs).1]

theorem cannot_identify (p : Nat.Primes) (a : Protocol) :
    ¬ ∀ s : Profile, (run (audit (model s) p) a).2 = s p := by
  obtain ⟨b,h⟩ := stable p a
  intro g
  have u := g (fun _ => b)
  have v := g (fun _ => b+1)
  rw [h _ le_rfl] at u
  rw [h _ (Nat.le_succ b)] at v
  exact (Nat.ne_of_lt (Nat.lt_succ_self b)) (u.symm.trans v)

theorem first_shortfall (s : Profile) (p : Nat.Primes) (k : ℕ) :
    (audit (model s) p ((p.val ^ k : ℕ) : ℤ)).1 < k ↔ s p < k := by
  rw [powers]
  simp

end BeyondFixedMarks.Menus
