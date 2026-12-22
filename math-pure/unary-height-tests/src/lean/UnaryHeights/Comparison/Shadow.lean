module

public import UnaryHeights.Comparison.Global

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem

-- Neither red(U) ⊔ red(V) = red(U ⊔ V) nor injectivity of red is assumed.
theorem red_join (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {i : Type} [Fintype i]
    {J : Type*} [Nonempty J] {v : J → A.M.Sub i} (d : Directed (· ≤ ·) v) :
    A.red p (⨆ j, v j) = ⨆ j, A.red p (v j) := by
  symm
  refine eq_of_le_of_rank_ge (M := (A.res p).M)
    (iSup_le fun j => (A.red p).monotone (le_iSup v j)) ?_
  rw [A.rank_red]
  refine (CompleteRankLattice.is_lub_gt d).2 ?_
  rintro _ ⟨j,rfl⟩
  change rank (M := A.M) (v j) ≤ _
  rw [← A.rank_red p]
  exact strict_mono_rank.monotone (le_iSup (fun k => A.red p (v k)) j)

def Shadow (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u : ℕ → Form Unit) :=
  (⨆ s : Finset ℕ, A.red p (s.sup fun n => ev A (u n))) = ⊤

theorem shadow (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u : ℕ → Form Unit) :
    Shadow A p u ↔ Covers A u := by
  let v := fun s : Finset ℕ => s.sup fun n => ev A (u n)
  have m : Monotone v := fun _ _ h => Finset.sup_mono h
  have e : (⨆ s, v s) = ⨆ n, ev A (u n) := by
    apply le_antisymm
    · exact iSup_le fun _ => Finset.sup_le fun n _ => le_iSup (fun k => ev A (u k)) n
    · exact iSup_le fun n => le_iSup_of_le {n} Finset.sup_singleton.ge
  change (⨆ s, A.red p (v s)) = ⊤ ↔ _
  rw [← red_join A p m.directed_le,e]
  unfold Covers
  constructor
  · intro h
    apply eq_of_le_of_rank_ge (M := A.M) le_top
    rw [← A.rank_red p (⨆ n, ev A (u n)),h]
    exact A.mass.le.trans (A.res p).mass.ge
  · intro h
    rw [h,A.red_eq_top]

theorem cross_prime (A B : ArithmeticGaussianGeometry) (p q : Nat.Primes) :
    (∀ u, Shadow A p u → Shadow B q u) ↔ ∃! f, Geometric A B f := by
  rw [← classification]
  simp only [shadow,Refines]

end RankComparison
