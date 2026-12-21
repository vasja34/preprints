import SymplecticTomography.ShtukaExperiment
import SymplecticTomography.Plane
import AbsoluteShtuka.Results.Construction

/-! The same arithmetic witness works for every size and prime. All targets
are computed from the actual filtrations, including on the quotient. -/
noncomputable section
open ArithmeticProofFramework Set
namespace SymplecticTomography.Shtuka

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (ι : Type) [Fintype ι] [LinearOrder ι]

def unary (q : Grid (Phase ι)) := observe A p (ι := ι) (.cut (realLabel q))
def mixed (q : Axes.Query ι) := observe A p (Axes.label q)
def original (q : Original.Query ι) := observe A p (ι := ι) (.meet (axis q.1) (axis q.2))
def sums (q : WithSums.Query (Phase ι)) :=
  observe A p (ι := ι) (.meet (WithSums.label q.1) (WithSums.label q.2))

theorem designs :
    Fixed (mixed A p ι) (target A) (inputs A ι) (Axes.design ι) ∧
    Fixed (original A p ι) (normalized ∘ target A) (inputs A ι) (Original.design ι) ∧
    Fixed (sums A p ι) (target A) (inputs A ι) (WithSums.design ι) := by
  refine ⟨(fixed_iff A p (ι := ι) Axes.label id _).mpr Axes.fixed, ?_, ?_⟩
  · exact (fixed_iff A p (ι := ι) (fun q : Original.Query ι => .meet (axis q.1) (axis q.2))
      normalized _).mpr Original.fixed
  · exact (fixed_iff A p (ι := ι) (fun q : WithSums.Query (Phase ι) =>
      .meet (WithSums.label q.1) (WithSums.label q.2)) id _).mpr WithSums.fixed

theorem budgets [Nonempty ι] (n : ℕ) :
    (Solves (unary A p ι) (target A) n (inputs A ι) ↔ budget ι + 1 ≤ n) ∧
    (Solves (mixed A p ι) (target A) n (inputs A ι) ↔ budget ι ≤ n) ∧
    (Solves (original A p ι) (normalized ∘ target A) n (inputs A ι) ↔ Fintype.card ι ^ 2 ≤ n) ∧
    (Solves (sums A p ι) (target A) n (inputs A ι) ↔ budget ι ≤ n) ∧
    (Solves (thresholds A p) (target A) n (inputs A ι) ↔ budget ι ≤ n) := by
  refine ⟨?_,?_,?_,?_,(threshold_transfer A p (ι := ι) n).trans (Quadrant.optimal n)⟩
  · exact (transfer A p (ι := ι) (fun q : Grid (Phase ι) => .cut (realLabel q)) id n).trans
      (single_optimal n)
  · exact (transfer A p (ι := ι) Axes.label id n).trans (Axes.optimal n)
  · exact (transfer A p (ι := ι) (fun q : Original.Query ι => .meet (axis q.1) (axis q.2))
      normalized n).trans (original_optimal n)
  · exact (transfer A p (ι := ι) (fun q : WithSums.Query (Phase ι) =>
      .meet (WithSums.label q.1) (WithSums.label q.2)) id n).trans (sum_optimal n)

open Plane in
theorem two_tips :
    ∃ z ∈ inputs A I, ∃ w ∈ inputs A I,
      target A z = sample 1 ∧ target A w = sample (-1) ∧ target A z ≠ target A w ∧
      (∀ p : Nat.Primes,
        layer A p ((z x).step 1) = layer A p ((w x).step 1) ∧
        layer A p ((z y).step 1) = layer A p ((w y).step 1) ∧
        layer A p ((z x).step 0 ⊓ (z y).step 0) = 3/8 ∧
        layer A p ((w x).step 0 ⊓ (w y).step 0) = 1/8) := by
  have lift (b : ℝ) : sample b ∈ target A '' inputs A I := by
    rw [image]
    exact sample_mem b
  obtain ⟨z,hz,ez⟩ := lift 1
  obtain ⟨w,hw,ew⟩ := lift (-1)
  obtain ⟨hne,hx,kx,hy,ky,_,_,hc,kc⟩ := sign_example
  have pos {s : Columns A I} (hs : s ∈ inputs A I) (i : Phase I) (p : Nat.Primes) :
      layer A p ((s i).step 1) = tailRank (energy (axis i) (target A s)) := by
    have h := evaluate A p (.cut (axis i)) hs
    rwa [observe, build_axis A hs, readRank] at h
  have meet {s : Columns A I} (hs : s ∈ inputs A I) (p : Nat.Primes) :
      layer A p ((s x).step 0 ⊓ (s y).step 0) = axisMeet x y (target A s) := by
    have h := evaluate A p (.meet (axis x) (axis y)) hs
    rw [observe, build_axis A hs, build_axis A hs] at h
    exact h
  refine ⟨z,hz,w,hw,ez,ew,by rwa [ez,ew],fun q => ?_⟩
  rw [pos hz, pos hw, pos hz, pos hw, meet hz, meet hw, ez, ew, hx, kx, hy, ky, hc, kc]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The witness is constructed, independently of the prime, dimension and budget.
The two arithmetic conclusions refer to that same term. -/
theorem absolute :
    let O := AbsoluteShtuka.witness
    AbsoluteShtuka.Laws.Arithmetic (AbsoluteShtuka.Laws.forget O) ∧
    AbsoluteShtuka.ImageRanks O ∧
    ∀ (ι : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι], ∀ p : Nat.Primes, ∀ n : ℕ,
      (Solves (unary O p ι) (target O) n (inputs O ι) ↔ budget ι + 1 ≤ n) ∧
      (Solves (mixed O p ι) (target O) n (inputs O ι) ↔ budget ι ≤ n) ∧
      (Solves (original O p ι) (normalized ∘ target O) n (inputs O ι) ↔ Fintype.card ι ^ 2 ≤ n) ∧
      (Solves (sums O p ι) (target O) n (inputs O ι) ↔ budget ι ≤ n) ∧
      (Solves (thresholds O p) (target O) n (inputs O ι) ↔ budget ι ≤ n) := by
  exact ⟨AbsoluteShtuka.arithmetic, AbsoluteShtuka.image_ranks,
    fun ι _ _ _ q n => budgets AbsoluteShtuka.witness q ι n⟩

end SymplecticTomography.Shtuka
