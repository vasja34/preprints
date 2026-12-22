module

public import UnaryHeights.Comparison.Order

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.InfAssocFromRowsTheory Matrix
open IntegralRealization IntegralRealization.Balance
variable {i j : Type} [Fintype i] [Fintype j]

-- The sole observation is the last coordinate of a rational expression,
-- measured in the local lattice modulo p. No special carrier enters this definition.
structure Probe where
  vars : Type
  [fin : Fintype vars]
  term : Form (vars ⊕ Unit)

attribute [instance] Probe.fin
def read (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (q : Probe) :=
  localRank A p (sndZ q.vars Unit) (ev A q.term)

def row [DecidableEq i] (t : Matrix Unit i ℤ) (e : Form i) : Probe :=
  {vars := i, term := e.map (intMatrixCast ℚ (fromRows (1 : Matrix i i ℤ) t))}

theorem read_row [DecidableEq i] (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (t : Matrix Unit i ℤ) (e : Form i) :
    read A p (row t e) = ztest A p t (ev A e) := by
  unfold read
  rw [← forced]
  exact graph_test A p t (ev A e)

def liftTerm (p : Nat.Primes) (t : Matrix Unit i ℤ) (e : Form i) : Form (Unit ⊕ i) :=
  let D := ((full Unit).comap (selImpl ℚ (Sum.inl : Unit → Unit ⊕ i))).inf
    (e.comap (selImpl ℚ (Sum.inr : i → Unit ⊕ i)))
  D.inf ((SubmoduleEval.bot Unit).comap (intMatrixCast ℚ (fromCols (pI p Unit) t)))

theorem lift_ev (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (t : Matrix Unit i ℤ) (e : Form i) :
    ev A (liftTerm p t e) = equations A p t (ev A e) := by
  unfold equations
  rw [direct_sum_submodules_eq_comap,← full_ev A]
  rfl

abbrev imageAt (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (t : Matrix j i ℤ) (e : Form i) :=
  (A.red p (ev A e)).map (intMatrixCast (AlgebraicClosureZMod p) t)

def point (k : j) := selImpl ℤ (fun _ : Unit => k)

theorem tail_eq [DecidableEq i] (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (t : Matrix j i ℤ) (e : Form i) (k : j) :
    imageAt A p (t * sndZ Unit i) (liftTerm p (point k * t) e) =
    imageAt A p t e ⊓ Sub.comap (selImpl (AlgebraicClosureZMod p) (fun _ : Unit => k)) ⊥ := by
  unfold imageAt
  rw [lift_ev,mul_identity_from_rows_from_cols,← h_identity,solve,mul_identity_from_rows_from_cols,← comap_eq_v,point,sel_identity_from_rows_from_cols,map_inf_comap]

theorem peel [DecidableEq i] (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (t : Matrix j i ℤ) (e : Form i) (k : j) :
    ztest A p t (ev A e) = read A p (row (point k * t) e) +
      ztest A p (t * sndZ Unit i) (ev A (liftTerm p (point k * t) e)) := by
  rw [read_row]
  change FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (imageAt A p t e) =
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (imageAt A p (point k * t) e) +
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (imageAt A p (t * sndZ Unit i) _)
  rw [tail_eq]
  have v : imageAt A p (point k * t) e =
      (imageAt A p t e).map (selImpl (AlgebraicClosureZMod p) (fun _ : Unit => k)) := by
    unfold imageAt point
    rw [mul_identity_from_rows_from_cols,sel_identity_from_rows_from_cols,h_identity]
  rw [v]
  exact rank_eq_rank_map_add_rank_inf_ker _ _

-- A single list works for every arithmetic object. Its size is bounded by the
-- number of output coordinates even though the intermediate arities grow.
theorem compress_on (p : Nat.Primes) (s : Finset j) (t : Matrix j i ℤ) (e : Form i)
    (z : ∀ (A : ArithmeticGaussianGeometry), ∀ x ∈ (imageAt A p t e).1, ∀ k, k ∉ s → x k = 0) :
    ∃ l : List Probe, l.length ≤ s.card ∧
      ∀ A : ArithmeticGaussianGeometry, ztest A p t (ev A e) = (l.map (read A p)).sum := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    refine ⟨[],le_rfl,fun A => ?_⟩
    have q : imageAt A p t e = ⊥ := bot_unique fun x hx => sub_iff_s_identity.mpr <|
      funext fun k => z A x hx k (Finset.notMem_empty k)
    change FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (imageAt A p t e) = 0
    rw [q,FiniteMassSubmoduleSystem.rank_bot]
  | @insert k s hk ih =>
    obtain ⟨l,d,w⟩ := ih (t * sndZ Unit i) (liftTerm p (point k * t) e) (by
      intro A x hx r hr
      rw [tail_eq,sub_matrix_eq,Submodule.mem_inf] at hx
      by_cases q : r = k
      · subst r
        exact congrFun (sub_iff_s_identity.mp (comap_submodule_iff_order_on_submodules.mp hx.2)) ()
      · exact z A x hx.1 r (by simp [q,hr]))
    refine ⟨row (point k * t) e :: l,by simpa [hk] using d,fun A => ?_⟩
    rw [peel A p t e k,w,List.map_cons,List.sum_cons]

theorem compress (p : Nat.Primes) (t : Matrix j i ℤ) (e : Form i) :
    ∃ l : List Probe, l.length ≤ Fintype.card j ∧
      ∀ A : ArithmeticGaussianGeometry, localRank A p t (ev A e) = (l.map (read A p)).sum := by
  obtain ⟨l,h,k⟩ := compress_on p Finset.univ t e (fun _ _ _ k hk => (hk (Finset.mem_univ k)).elim)
  exact ⟨l,h,fun A => (forced A p t _).symm.trans (k A)⟩

end RankComparison
