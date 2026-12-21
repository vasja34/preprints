import SymplecticTomography.ShtukaTomography
import SymplecticTomography.FixedDesigns
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier

/-! Checks on the actual index, arbitrary choices of prime and the same fixed
unary lists used in the matrix experiment. -/
noncomputable section
open ArithmeticProofFramework
open scoped ENNReal
namespace SymplecticTomography.Shtuka
open Quadrant

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    {ι : Type} [Fintype ι] [LinearOrder ι]

theorem binary_size {α : Type} [Fintype α] [DecidableEq α] (i : α) (s : MixedAlphabetIndex)
    (hs : s ∈ (MarkedPaths.binary α).site i) : CoordinateAlphabet.size s = 2 := by
  obtain rfl := Finset.mem_singleton.mp hs
  rfl

/-- Passing to a real number never converts an infinite value to zero here. -/
theorem finite_layer (U : A.M.Sub Unit) :
    (A.pl p).T.rel (A.realize p U) ((A.pl p).T.scale 1 ((A.pl p).T.o.pow Unit)) ≠ ∞ :=
  InfAssocFromRowsTheory.rel_scale_ne_top (A.isPure_and_localRank_eq_rank p U).1.1 1

theorem threshold_places (n : ℕ) :
    Solves (fun q : Nat.Primes × Request (Phase ι) => thresholds A q.1 q.2)
        (target A) n (inputs A ι) ↔
      Solves (thresholds A p) (target A) n (inputs A ι) := by
  have e (t : Nat.Primes) (q : Request (Phase ι)) (z : Columns A ι) :
      thresholds A t q z = thresholds A p q z := same_place_value A t p _
  constructor
  · intro h
    apply h.simulate
    rintro ⟨t,q⟩
    exact ⟨q, fun x _ y _ hxy => (e t q x).trans (hxy.trans (e t q y).symm)⟩
  · intro h
    exact h.simulate fun q => ⟨(p,q), fun _ _ _ _ hxy => hxy⟩

theorem unary_list (qs : List (Grid (Phase ι))) :
    Fixed (unary A p ι) (target A) (inputs A ι) qs ↔
      Fixed integerEnergy id (model ι) qs := by
  have base : Fixed (unary A p ι) (target A) (inputs A ι) qs ↔
      Fixed singleRank id (model ι) qs :=
    fixed_iff A p (ι := ι) (fun q => .cut (realLabel q)) id qs
  rw [base]
  constructor
  · exact fun h G hg H hh e => h G hg H hh fun q hq => congrArg tailRank (e q hq)
  · exact fun h G hg H hh e => h G hg H hh fun q hq =>
      (tail_inj (pair_nonneg hg.1 _) (pair_nonneg hh.1 _)).mp (e q hq)

theorem unary_bounds [Nonempty ι] :
    (∀ qs, Fixed (unary A p ι) (target A) (inputs A ι) qs → budget ι + 1 ≤ qs.length) ∧
    (∃ qs, List.length qs = budget ι + Fintype.card ι ∧
      Fixed (unary A p ι) (target A) (inputs A ι) qs) := by
  obtain ⟨h,qs,hq,he,_⟩ := fixed_bounds (ι := ι)
  exact ⟨fun l hl => h l (.inl ((unary_list A p l).mp hl)), qs,hq,(unary_list A p qs).mpr he⟩

theorem unary_small (g n : ℕ) (h₁ : 1 ≤ g) (h₄ : g ≤ 4) :
    (∃ qs, List.length qs ≤ n ∧ Fixed (unary A p (Fin g)) (target A) (inputs A (Fin g)) qs) ↔
      g * (g+1) + 1 ≤ n := by
  have : NeZero g := ⟨by omega⟩
  constructor
  · rintro ⟨qs,hq,h⟩
    simpa [budget] using (le_trans ((unary_bounds A p (ι := Fin g)).1 qs h) hq)
  · intro hn
    obtain ⟨qs,hq,h,_⟩ := small_design g h₁ h₄
    exact ⟨qs,by simpa [hq,budget] using hn,(unary_list A p qs).mpr h⟩

end SymplecticTomography.Shtuka
