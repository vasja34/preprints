module

public import AbsoluteShtuka.Realization.NumericalBridge
public import AbsoluteShtuka.Realization.Interaction
public import AbsoluteShtuka.Profiles.Depth
public import AbsoluteShtuka.Recognition.Multiplicity
public import AbsoluteShtuka.Recognition.VectorGap
public import AbsoluteShtuka.Approximation.SpecialTerms
public import AbsoluteShtuka.Realization.Coefficients
public import AbsoluteShtuka.Realization.FiniteSupport
public import AbsoluteShtuka.Recognition.Thresholds
public import AbsoluteShtuka.Realization.Inside

@[expose] public section


/-!
A real A5 example. A single integer column fills the rational space.
The local cost is the complement index of Product.lean, not the A6
image defect. The formulas apply to every nonzero integer column.
-/
noncomputable section
namespace AbsoluteShtuka.Reader
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Laws AbsoluteShtuka.Allowance
open scoped ENNReal

def entry (q : ℤ) : Matrix Unit (Fin 1) ℤ := fun _ _ => q

theorem single {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (q : R) (S : M.Sub Unit) :
    Sub.columnImage (fun _ : Unit => q) S = S.map (q • (1 : Matrix Unit Unit R)) := by
  apply congrArg S.map
  ext i j
  simp [Subsingleton.elim i j]

variable (A : ArithmeticGaussianGeometry) (q : ℤ) (nz : q ≠ 0)
include nz

theorem admissible :
    step A 0 ∈ cutsOf (forget A).q ∧
    chain A 0 = BinaryForms.piSubspace (fun _ : Unit => step A 0) ∧
    (∀ i : Fin 1, chain A (i+1) = chain A i ⊔
      Sub.columnImage (fun j => (entry q j i : ℚ)) ⊤) ∧ chain A 1 = ⊤ := by
  obtain ⟨a,b,_,c⟩ := eligible_chain A
  refine ⟨a,b,fun i => ?_,c⟩
  unfold entry
  rw [single,Sub.smul_mem_map_smul_eq (Int.cast_ne_zero.mpr nz).isUnit,Sub.matrix_eq_s,sup_eq_right.mpr le_top]
  rfl

theorem table :
    Transport (entry q) (fun _ => rank (M := A.M) (step A 0))
      (fun i => rank (M := A.M) (chain A (i+1)) - rank (M := A.M) (chain A i)) weights ∧
    entropyCost (entry q) (fun _ => rank (M := A.M) (step A 0)) weights =
      Real.log 2 + Real.log |(q : ℝ)| / 2 := by
  obtain ⟨⟨a,_,b,c⟩,_⟩ := cost A
  refine ⟨⟨a,fun _ _ h => (nz h).elim,b,c⟩,?_⟩
  simp [entropyCost,half,entry,weights]
  ring

def localTerm (B : ArithmeticGaussianGeometry) (n : ℤ) (p : Nat.Primes) :=
  (B.pl p).T.rel (B.realize p (chain B 1))
    (B.realize p (chain B 0) ⊔ Sub.columnImage (fun j => entry n j 0) (B.pl p).T.o)

theorem local_term (p : Nat.Primes) :
    localTerm A q p = ENNReal.ofReal ((padicValInt p.val q : ℝ) / 2) := by
  have e := AbsoluteShtuka.Ranks.complement_local A p (step A 0)
    (Nat.cast_nonneg (α := ℝ) (padicValInt p.val q))
  rw [half,Fintype.card_unit,Nat.cast_one,show (1:ℝ)-1/2 = 1/2 by norm_num,
    mul_one_div] at e
  change (A.pl p).T.rel (A.realize p (⊤ : A.M.Sub Unit))
    (A.realize p (step A 0) ⊔ Sub.columnImage (fun _ : Unit => q) (A.pl p).T.o) = _
  rw [AbsoluteShtuka.Realization.sp_top, single, ← Sub.n_identity (A.pl p).T.o,
    A.map_smul_eq_scale_padicValInt p _ ClosedSubmoduleSystem.h_ss_identity_mem q nz]
  rw [Sub.n_identity ((A.pl p).T.o.pow Unit)]
  exact e

theorem weighted :
    HasSum (fun p : Nat.Primes => Real.log p.val * (localTerm A q p).toReal)
      (Real.log |(q : ℝ)| / 2) := by
  have h := AbsoluteShtuka.Ranks.complement_product A q (step A 0)
  rw [half,Fintype.card_unit,Nat.cast_one,show (1:ℝ)-1/2 = 1/2 by norm_num,mul_one_div] at h
  refine h.congr_fun fun p => ?_
  rw [AbsoluteShtuka.Ranks.complement_local A p _ (Nat.cast_nonneg _),half,Fintype.card_unit,
    Nat.cast_one,show (1:ℝ)-1/2 = 1/2 by norm_num,mul_one_div,local_term A q nz]

omit nz in
private theorem sum_real (f : Nat.Primes → ℝ≥0∞) (x : ℝ)
    (hf : ∀ p, f p ≠ ⊤)
    (h : HasSum (fun p => Real.log p.val * (f p).toReal) x) :
    (∑' p, ENNReal.ofReal (Real.log p.val) * f p) = ENNReal.ofReal x := by
  have h0 : ∀ p : Nat.Primes, 0 ≤ Real.log p.val * (f p).toReal :=
    fun p => mul_nonneg (Real.log_natCast_nonneg p.val) ENNReal.toReal_nonneg
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 h.summable]
  refine tsum_congr fun p => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg p.val), ENNReal.ofReal_toReal (hf p)]

omit nz in
theorem expand :
    globalCost (forget A).q (forget A).T (forget A).sp (entry q) (chain A) =
      ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p.val) * localTerm A q p := by
  unfold globalCost
  refine tsum_congr fun p => congrArg (fun x => ENNReal.ofReal (Real.log p.val) * x) ?_
  exact Fintype.sum_unique _

theorem combined :
    globalCost (forget A).q (forget A).T (forget A).sp (entry q) (chain A) =
      ENNReal.ofReal (Real.log |(q : ℝ)| / 2) := by
  apply (expand A q).trans
  refine sum_real _ _ (fun p => ?_) (weighted A q nz)
  rw [local_term A q nz]
  exact ENNReal.ofReal_ne_top

end AbsoluteShtuka.Reader

namespace AbsoluteShtuka.Columns

/-- Compare the third column e₁ + e₂ with e₃. With at most two nonzero
coefficients each list has trivial relations. The full lists differ. -/
def flat (a b c : ℚ) : ℚ × ℚ × ℚ := (a+c, b+c, 0)
def spatial (a b c : ℚ) : ℚ × ℚ × ℚ := (a, b, c)

theorem pairs (a b c : ℚ) (h : a = 0 ∨ b = 0 ∨ c = 0) :
    (flat a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0) ∧
    (spatial a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0) := by
  simp only [flat, spatial, Prod.mk_eq_zero, and_true]
  rcases h with e | e | e <;> subst_vars <;> simp <;> grind

theorem joint :
    flat (-1) (-1) 1 = 0 ∧
    ∀ a b c : ℚ, spatial a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · norm_num [flat, Prod.mk_eq_zero]
  · simp [spatial, Prod.mk_eq_zero]

end AbsoluteShtuka.Columns

namespace AbsoluteShtuka.Reader

/-- The miniature clock used to introduce kernels. -/
theorem clock_kernel : ∀ x : Fin 9, (3 * x.val) % 9 = 0 ↔
    x.val = 0 ∨ x.val = 3 ∨ x.val = 6 := by decide

private theorem exact_exponent {p n : ℕ} {a : ℤ} (hp : p ≠ 1)
    (low : (p : ℤ) ^ n ∣ a) (high : ¬ (p : ℤ) ^ (n + 1) ∣ a) : padicValInt p a = n := by
  rw [padicValInt_dvd_iff_of_ne_one hp] at low high
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => high (.inr h))
    (low.resolve_left fun h => high (.inl h))

/-- The local exponents in the two budget examples. -/
theorem budget_exponents :
    padicValInt 2 6 = 1 ∧ padicValInt 3 6 = 1 ∧
    padicValInt 2 12 = 2 ∧ padicValInt 3 12 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply exact_exponent <;> decide

/-- The three requests and the next distinguishing power in the depth experiment. -/
theorem panel_exponents :
    padicValInt 3 12 = 1 ∧ padicValInt 3 45 = 2 ∧ padicValInt 3 81 = 4 ∧
    (3 : ℤ) ^ 5 = 243 ∧ padicValInt 3 243 = 5 := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩ <;> apply exact_exponent <;> decide

end AbsoluteShtuka.Reader

namespace AbsoluteShtuka.Reader
open ArithmeticProofFramework AbsoluteShtuka.Realization AbsoluteShtuka.Profiles
open scoped ENNReal

abbrev atThree : Nat.Primes := ⟨3, by decide⟩

/-- The panel of ordinary integers in the reader's experiment, in a single realization
at each of the two depths. The final pair has different readings in both coordinates. -/
theorem panel_readings (A : ArithmeticGaussianGeometry) :
    let R := fun (h : ℕ) (q : ℤ) => readings (deep A (fun _ => h)) atThree q
    R 4 12 = (1,2) ∧ R 5 12 = (1,2) ∧ R 4 45 = (2,4) ∧ R 5 45 = (2,4) ∧
    R 4 81 = (4,8) ∧ R 5 81 = (4,8) ∧ R 4 243 = (4,9) ∧ R 5 243 = (5,10) := by
  obtain ⟨a, b, c, _, d⟩ := panel_exponents
  dsimp only
  simp (disch := decide) only [depth_formula]
  norm_num [atThree, a, b, c, d, min_def]

end AbsoluteShtuka.Reader

namespace AbsoluteShtuka.Ranks
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.FiniteMassSubmoduleSystem (rank sub_card_eq rank_bot)
variable {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)

/-- The two off-diagonal summands in the doubling experiment have equal mass
but maximal distance. The diagonal of any marked half stays fixed. -/
theorem exchange_table (hm : M.mass = 1) (U : M.Sub Unit)
    (hu : rank (M := M) U = 1 / 2) :
    let J := (incl M).app Unit U
    let g := (swap M).app Unit
    rank (M := twin M) J = 1 / 2 ∧ g J = J ∧
    ∃ X : (twin M).Sub Unit,
      (proj M true).app Unit X = ⊤ ∧ (proj M false).app Unit X = ⊥ ∧
      (proj M true).app Unit (g X) = ⊥ ∧ (proj M false).app Unit (g X) = ⊤ ∧
      rank (M := twin M) X = 1 / 2 ∧ rank (M := twin M) (g X) = 1 / 2 ∧
      RealValuedLattice.rankDistance X (g X) = 1 := by
  let s : Bool → M.Sub Unit := fun b => if b then ⊤ else ⊥
  let X : (twin M).Sub Unit := productSubmodulesSub (M := fun _ : Bool => M.toSubmoduleSystem) s
  have c (b : Bool) : (proj M b).app Unit X = s b :=
    (exists_component_hom (N := fun _ : Bool => M.toSubmoduleSystem) b).choose_spec Unit s
  have d (b : Bool) : (proj M b).app Unit ((swap M).app Unit X) = s (!b) := by
    rw [swap, pair_proj, Hom.app_eq_a, c]
  change rank (M := M) (⊤ : M.Sub Unit) = 1 at hm
  refine ⟨(incl_dim M Unit U).trans hu, swap_incl M _, X, c true, c false, d true, d false, ?_, ?_, ?_⟩
  · rw [mean, c, c]
    simp [s, ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank_bot, hm]
  · rw [mean, d, d]
    simp [s, ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank_bot, hm]
  · rw [RealValuedLattice.rankDistance, sub_card_eq, sub_card_eq, mean, mean]
    simp only [Hom.app_sup, Hom.app_identity, c, d]
    norm_num [s, ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank_bot, hm]
end AbsoluteShtuka.Ranks

namespace AbsoluteShtuka.Coefficients
open ArithmeticProofFramework AbsoluteShtuka.Realization
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {p : Nat.Primes} {ι : Type} [Fintype ι]

/-- Joint continuity in the finite-agreement topology, uniformly in the
two coefficient automorphisms near a fixed subspace. -/
theorem joint_continuity (Y : Bundle p ι) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Set (AlgebraicClosureZMod p), S.Finite ∧
      ∀ g f : GroupAt p, Set.EqOn g f S → ∀ X : Bundle p ι, dist X Y < ε / 2 →
      dist (act g ι X) (act f ι Y) < ε := by
  obtain ⟨S, fin, agreement⟩ := continuity Y (half_pos he)
  refine ⟨S, fin, fun g f h X near => ?_⟩
  refine (dist_triangle _ (act g ι Y) _).trans_lt ?_
  rw [(iso g).dist_eq]
  exact (add_lt_add near (agreement g f h)).trans_eq (add_halves ε)
end AbsoluteShtuka.Coefficients

namespace AbsoluteShtuka.Coefficients
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
variable {K : Type} [Field K]

def slope (a : K) : Matrix Bool Unit K := Matrix.of fun b _ => if b then a else 1

theorem slope_injective (M : FiniteMassSubmoduleSystem.{0} K) (mass : M.mass = 1)
    (a b : K) (h : (⊤ : M.Sub Unit).map (slope a) = (⊤ : M.Sub Unit).map (slope b)) :
    a = b := by
  have : Nontrivial M.W := by
    by_contra! hs
    have e : (⊤ : M.Sub Unit) ≤ ⊥ := by
      intro x _
      change x = 0
      exact Subsingleton.elim _ _
    unfold FiniteMassSubmoduleSystem.mass at mass
    rw [le_bot_iff.mp e, FiniteMassSubmoduleSystem.rank_bot] at mass
    exact zero_ne_one mass
  obtain ⟨x, hx⟩ := exists_ne (0 : M.W)
  have w : arithmeticAction M.W (slope a) (fun _ => x) ∈
      ((⊤ : M.Sub Unit).map (slope b)).val := by
    rw [← h]
    exact Sub.spec_iff_top.mpr ⟨_, Submodule.mem_top, rfl⟩
  obtain ⟨y, _, hy⟩ := Sub.spec_iff_top.mp w
  have e := congrFun hy false
  have d := congrFun hy true
  simp [arithmetic_action_eq_sum, slope] at d e
  rw [e] at d
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, d, sub_self] :
    (a - b) • x = 0)).resolve_right hx)

theorem two_cycle {K : Type} [Field K] [CharP K 2] (a : K)
    (h : a ^ 2 + a + 1 = 0) : a ^ 2 ≠ a ∧ (a ^ 2) ^ 2 = a := by
  constructor
  · intro e
    rw [e, CharTwo.add_self_eq_zero, zero_add] at h
    exact one_ne_zero h
  · have c : a ^ 3 = 1 := by
      apply sub_eq_zero.mp
      calc
        _ = (a - 1) * (a ^ 2 + a + 1) := by ring
        _ = 0 := by rw [h, mul_zero]
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, c, one_mul]

theorem slope_exists :
    ∃ a : AlgebraicClosure (ZMod 2), a ^ 2 + a + 1 = 0 := by
  obtain ⟨x, hx⟩ := AbsoluteShtuka.FieldControl.exists_slope
  let f : GaloisField 2 2 →ₐ[ZMod 2] AlgebraicClosure (ZMod 2) := IsAlgClosed.lift
  exact ⟨f x, by simpa using congrArg f hx⟩

end AbsoluteShtuka.Coefficients

namespace AbsoluteShtuka.Coefficients
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Ranks AbsoluteShtuka.Realization

abbrev atTwo : Nat.Primes := ⟨2, by decide⟩

/-- A query with no constraint on the marked top, outputting (x, a x). -/
def graphQuery (a : AlgebraicClosureZMod atTwo) : Query omegaPrime atTwo Bool :=
  ⟨Unit, Unit, ⊤, slope a, 0⟩

theorem graph_value (a : AlgebraicClosureZMod atTwo) :
    (graphQuery a).value = (⊤ : (omegaPrime.res atTwo).M.Sub Unit).map (slope a) := by
  dsimp only [Query.value, graphQuery]
  rw [Sub.comap_submodule_eq_top, inf_top_eq, omegaPrime.red_eq_top]

theorem graph_twist (a : AlgebraicClosureZMod atTwo) :
    subspaceFrobenius atTwo Bool (graphQuery a).value = (graphQuery (a ^ 2)).value := by
  rw [phi_query]
  have eq : (slope a).map (· ^ atTwo.val) = slope (a ^ 2) := by
    ext b j
    cases b <;> simp [slope, atTwo]
  simp only [Query.twist, graphQuery, eq, Matrix.map_zero (fun x : AlgebraicClosureZMod atTwo =>
      x ^ atTwo.val) (zero_pow atTwo.property.ne_zero)]
  rfl

/-- An actual two-cycle of distinguished submodules. The underlying marked
reduction is fixed. The two graphs remember the order of the conjugate slopes. -/
theorem graph_cycle :
    ∃ a : AlgebraicClosureZMod atTwo, a ^ 2 + a + 1 = 0 ∧
      (graphQuery a).value ≠ (graphQuery (a ^ 2)).value ∧
      subspaceFrobenius atTwo Bool (graphQuery a).value = (graphQuery (a ^ 2)).value ∧
      subspaceFrobenius atTwo Bool (graphQuery (a ^ 2)).value = (graphQuery a).value := by
  let : Fact atTwo.val.Prime := ⟨atTwo.property⟩
  obtain ⟨a, ha⟩ := slope_exists
  obtain ⟨ne, back⟩ := two_cycle a ha
  refine ⟨a, ha, ?_, graph_twist a, ?_⟩
  · intro h
    rw [graph_value, graph_value] at h
    exact ne (slope_injective _ (omegaPrime.res atTwo).mass _ _ h).symm
  · rw [graph_twist, back]

end AbsoluteShtuka.Coefficients
