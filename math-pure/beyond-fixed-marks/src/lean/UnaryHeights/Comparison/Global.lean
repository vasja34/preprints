module

public import UnaryHeights.Comparison.Symmetry

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem IntegralRealization.Balance
open RankConstruction (FixedRanks)
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes}

abbrev PairAt (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) := Arrow A B × Special A B p
def Local (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (z : PairAt A B p) :=
  Geometric A B z.1 ∧ Link A B p z.1 z.2
theorem at_most_one (c : Core A p) {u v : PairAt A B p} (h : Local A B p u) (k : Local A B p v) :
    u = v := by
  have e := determined h.1 k.1
  exact Prod.ext e (link_unique c h.2 (e.symm ▸ k.2 : Link A B p u.1 v.2))

theorem at_prime (ca : Core A p) (cb : Core B p) (a : FixedRanks A) (b : FixedRanks B) :
    Ranking A B p ↔ ∃! u : PairAt A B p, Local A B p u ∧ Measured A B p u.2 := by
  rw [ranking_iff]
  constructor
  · intro h
    have g := geometric (rational h)
    obtain ⟨m,w⟩ := lift ca cb g (canonical h a b)
    exact ⟨(_,m),⟨⟨g,w.1⟩,w.2⟩,fun _ k => at_most_one ca k.1 ⟨g,w.1⟩⟩
  · rintro ⟨_,⟨⟨g,w⟩,d⟩,-⟩
    exact necessary g w d

abbrev Family (A B : ArithmeticGaussianGeometry) := Arrow A B × (∀ l, Special A B l)
def Compatible (A B : ArithmeticGaussianGeometry) (u : Family A B) :=
  Geometric A B u.1 ∧ ∀ l, Link A B l u.1 (u.2 l)
def Entire (A : ArithmeticGaussianGeometry) := FixedRanks A ∧ ∀ l, Core A l
def Global (A B : ArithmeticGaussianGeometry) (u : Family A B) :=
  Compatible A B u ∧ ∀ l, Measured A B l (u.2 l)
def Spectrum (A B : ArithmeticGaussianGeometry) := ∀ l, Ranking A B l

theorem unique (c : ∀ l, Core A l) {u v : Family A B}
    (h : Compatible A B u) (k : Compatible A B v) : u = v := by
  have e := determined h.1 k.1
  refine Prod.ext e (funext fun l => ?_)
  exact link_unique (c l) (h.2 l) (e.symm ▸ k.2 l : Link A B l u.1 (v.2 l))

-- The independently reconstructed rational arrows at different primes coincide.
theorem same_rational {q : Nat.Primes} (h : Transfers A B p) (k : Transfers A B q) :
    arrow (rational h) = arrow (rational k) :=
  determined (geometric (rational h)) (geometric (rational k))

theorem global_iff (a : Entire A) (b : Entire B) :
    Spectrum A B ↔ ∃! u : Family A B, Global A B u := by
  constructor
  · intro h
    choose u hu using fun l => ((at_prime (a.2 l) (b.2 l) a.1 b.1).mp (h l)).exists
    let two : Nat.Primes := ⟨2,Nat.prime_two⟩
    let z : Family A B := ((u two).1,fun l => (u l).2)
    have e (l) : z.1 = (u l).1 := determined (hu two).1.1 (hu l).1.1
    have k : Compatible A B z := by
      refine ⟨(hu two).1.1,fun l => ?_⟩
      rw [e l]
      exact (hu l).1.2
    exact ⟨z,⟨k,fun l => (hu l).2⟩,fun _ hx => unique a.2 hx.1 k⟩
  · rintro ⟨u,⟨⟨g,w⟩,d⟩,-⟩ l
    exact ranking_iff.mpr (necessary g (w l) (d l))

theorem spectrum_symm (h : Spectrum A B) : Spectrum B A :=
  fun l => ranking_iff.mpr (reverse (ranking_iff.mp (h l)))

theorem failures (a : Entire A) (b : Entire B) (none : ¬∃ u, Global A B u) :
    ∃ l, (∃ q r, Above A l q r ∧ ¬ Above B l q r) ∧
         (∃ q r, Above B l q r ∧ ¬ Above A l q r) := by
  have bad : ¬ ∀ l, Transfers A B l := fun h =>
    none ((global_iff a b).mp fun l => ranking_iff.mpr (h l)).exists
  obtain ⟨l,h⟩ := not_forall.mp bad
  have k : ¬ Transfers B A l := fun t => h (reverse t)
  unfold Transfers at h k
  push Not at h k
  exact ⟨l,h,k⟩

end RankComparison
