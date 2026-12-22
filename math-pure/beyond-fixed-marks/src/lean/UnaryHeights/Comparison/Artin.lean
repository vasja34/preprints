module

public import UnaryHeights.Comparison.Degrees

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework Function
open RankConstruction (Query)
open IntegralRealization.Balance
variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes}

-- This property contains no given finite etale algebra or choice of embeddings.
def Artin (C : ArithmeticGaussianGeometry) (l : Nat.Primes) : Prop :=
  letI : Fact l.val.Prime := ⟨l.2⟩
  Nonempty (Frob C l) ∧
  (∀ a b : Frob C l, ∀ k [Fintype k], a.run k = b.run k) ∧
  ∀ a : Frob C l,
    (∀ i [Fintype i] (q : Query C l i),
      let F := ⇑(a.run i)
      let O := Cycle.Orbit F q.value
      let R := Cycle.R F q.value l.val (AlgebraicClosureZMod l)
      let e := Cycle.eval F q.value l.val (AlgebraicClosureZMod l)
      0 < minimalPeriod F q.value ∧ Module.Finite (ZMod l.val) R ∧ Algebra.Etale (ZMod l.val) R ∧
      Module.finrank (ZMod l.val) R = minimalPeriod F q.value ∧
      Bijective e ∧ ∀ (y : O) (u : R), e (Cycle.next F q.value y) u = (e y u) ^ l.val) ∧
    (∀ d : ℕ, 0 < d → ∃ b : AlgebraicClosureZMod l,
      let F := ⇑(a.run Bool)
      let U := (lineQuery C b).value
      minimalPeriod F U = d ∧ Module.finrank (ZMod l.val) (Cycle.R F U l.val (AlgebraicClosureZMod l)) = d) ∧
    ∀ i j [Fintype i] [Fintype j] (q : Query C l i) (r : Query C l j),
      Bijective (Cycle.pull (f := ⇑(a.run i)) (x := q.value)
        (g := ⇑(a.run j)) (y := r.value) l.val (AlgebraicClosureZMod l))

theorem forced_artin (c : Core A p) (a : Nonempty (Frob A p)) : Artin A p := by
  let _ : Fact p.val.Prime := ⟨p.2⟩
  refine ⟨a,fun b t i _ => twist_unique c b t i,fun b => ⟨?_,?_,?_⟩⟩
  · intro i _ q
    have t := periodic b q
    obtain ⟨m,e,k⟩ := Cycle.finite_etale _ _ p.val (AlgebraicClosureZMod p) t
    exact ⟨t,m,e,k,Cycle.points _ _ p.val (AlgebraicClosureZMod p) t,Cycle.eval_step _ _ p.val (AlgebraicClosureZMod p)⟩
  · intro d hd
    obtain ⟨z,h⟩ := all_degrees b d hd
    exact ⟨z,h,(Cycle.finite_etale _ _ p.val (AlgebraicClosureZMod p) (periodic b (lineQuery A z))).2.2.trans h⟩
  · intro i j _ _ q r
    exact Cycle.full p.val (AlgebraicClosureZMod p) (periodic b r)

theorem from_axioms (h : Certified A) (p : Nat.Primes) : Artin A p :=
  forced_artin (h.2.1.2 p) (twist_exists p h)

theorem absolute_artin : Certified omega ∧ ∀ p, Artin omega p :=
  ⟨certified,from_axioms certified⟩

theorem global_conclusion : ∃ A : ArithmeticGaussianGeometry, Certified A ∧ (∀ p, Artin A p) ∧
    (∀ B : ArithmeticGaussianGeometry, Entire B → (Spectrum A B ↔ ∃! u, Global A B u)) ∧
    ∀ B : ArithmeticGaussianGeometry, ∀ u v, Compatible A B u → Compatible A B v → u = v := by
  obtain ⟨C,a,h⟩ := constructed
  exact ⟨C,a,from_axioms a,h⟩

end RankComparison
