module

public import AbsoluteShtuka.Results.Construction
public import AbsoluteShtuka.Results.Mass
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowEqMatrix

@[expose] public section


/-!
A two-way correspondence for the typed numerical data. The reverse map
keeps the given lift, all labelled filtrations, and every reduction.
-/
noncomputable section
namespace AbsoluteShtuka.Correspondence

open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.RadialMetricAction AbsoluteShtuka.Laws Matrix
open scoped ENNReal BigOperators

/-- Convert one covariance factorization to the universal Gaussian law.
No nonsingularity of the covariance matrix is required. -/
def field {K : Type} [Field K] (B : FieldData K) (h : Gaussian B) : GaussianGeometry K where
  M := B.M
  mass := h.mass
  F := B.F
  act := B.act
  rank_act := h.invariant
  act_step_eq_step_move g x a hx := h.equivariant g x a ((eligible x).mpr hx)
  chain := by
    intro I x y _ _ hc p q r hp hq hr a b
    obtain ⟨u,v,w,hu,hv,hw,tail⟩ := h.chain I x y
      ((on_iff x I).mpr hc.1) ((on_iff y I).mpr hc.2.1) hc.2.2
    exact (tail a b).trans (law_linear_combination_eq (hu.trans hp.symm) (hv.trans hq.symm) (hw.trans hr.symm) a b)
  normal x y hx hy := h.pair x y ((eligible x).mpr hx) ((eligible y).mpr hy)
  scale c x hc hx := h.scale c x hc ((eligible x).mpr hx)
  add I J x y hx hy hIJ := h.add I J x y ((on_iff x I).mpr hx) ((on_iff y J).mpr hy) hIJ
  lift r I x hx := h.lift r I x ((on_iff x I).mpr hx)
  dist_lift r I x y hx hy := h.distance r I x y ((on_iff x I).mpr hx) ((on_iff y I).mpr hy)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact h.copies c v x a fun i j => (on_iff _ _).mpr (hx i j)

/-- The extra identity columns carry precisely the original masses.
The table is defined for arbitrary finite index types, including empty ones. -/
theorem restore_identity {J L : Type} [Fintype J] [Fintype L] [DecidableEq J]
    (v : Matrix J L ℤ) (d : J → ℝ) (e : L → ℝ) (u : Matrix J L ℝ)
    (hd : ∀ j, 0 ≤ d j) (h : Transport v d e u) :
    let w : Matrix J (J ⊕ L) ℝ := fromCols (diagonal d) u
    IsRowAllocation (fromCols 1 v) (Sum.elim d e) w ∧
      logWeightPlusEntropy (fromCols 1 v) w = entropyCost v d u := by
  intro w
  have diag (j : J) : w j (.inl j) = d j := by simp [w]
  have off (j k : J) (hne : j ≠ k) : w j (.inl k) = 0 := by simp [w, diagonal, hne]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro j (k | i)
    · by_cases he : j = k
      · subst k
        rw [diag]
        exact hd j
      · rw [off j k he]
    · exact h.1 j i
  · rintro j (k | i) hz
    · apply off
      intro he
      subst k
      simp at hz
    · exact h.2.1 j i hz
  · intro j
    rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun i _ hi => off j i hi.symm)
      (by simp), diag]
    change d j + ∑ i, u j i = 1
    rw [h.2.2.1 j, add_sub_cancel]
  · rintro (k | i)
    · rw [Finset.sum_eq_single k (fun j _ hj => off j k hj) (by simp), diag]
      rfl
    · exact h.2.2.2 i
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_sum_type, Finset.sum_eq_single j]
    · simp [w, Real.negMulLog]
    · intro i _ ne
      simp [off j i ne.symm]
    · simp

/-- Deleting the forced identity block is a cost-preserving bijection, also
when the row or column type is empty. -/
theorem table_equivalence {J L : Type} [Fintype J] [Fintype L] [DecidableEq J]
    (v : Matrix J L ℤ) (d : J → ℝ) (e : L → ℝ) (hd : ∀ j, 0 ≤ d j) :
    ∃ E : {w // IsRowAllocation (fromCols 1 v) (Sum.elim d e) w} ≃
        {u // Transport v d e u},
      (∀ w, logWeightPlusEntropy (fromCols 1 v) w.val = entropyCost v d (E w).val) ∧
      ∀ u, (E.symm u).val = fromCols (diagonal d) u.val := by
  let E : {w // IsRowAllocation (fromCols 1 v) (Sum.elim d e) w} ≃
      {u // Transport v d e u} :=
    { toFun := fun w => ⟨_, (remove_identity v d e w.val w.property).1⟩
      invFun := fun u => ⟨_, (restore_identity v d e u.val hd u.property).1⟩
      left_inv := fun w => Subtype.ext (remove_identity v d e w.val w.property).2.2
      right_inv := fun _ => Subtype.ext rfl }
  exact ⟨E, fun w => (remove_identity v d e w.val w.property).2.1, fun _ => rfl⟩

variable (D : AbsoluteShtuka.Laws.Data)

/-- Retain the supplied continuous lift at every filtration. -/
def place (h : AbsoluteShtuka.Laws.Arithmetic D) (p : Nat.Primes) : GeometryPlace (D.q.M.Sub Unit) where
  T := D.T p
  totalRank_eq_one := h.gaussian.mass
  realize := D.sp p
  pure := (h.places p).pure
  rank_realize := (h.places p).rank
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨D.lift p 0, trivial⟩⟩
  realizeFiltration := D.lift p
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (h.places p).continuous
  isLUB_realizeFiltration := (h.places p).least

/-- Assemble the bundled type from the readable separate clauses. -/
def pack (h : AbsoluteShtuka.Laws.Arithmetic D) : ArithmeticGaussianGeometry where
  toGaussianGeometry := field D.q h.gaussian
  prod := by
    have hs (I : Support) : stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration D.q.F I = supportedCuts D.q I := by
      ext U
      exact ⟨fun ⟨x,a,_,hx,e⟩ => ⟨x,a,(on_iff x I).mpr hx,e⟩,
        fun ⟨x,a,hx,e⟩ => ⟨x,a,⟨I,(on_iff x I).mp hx⟩,(on_iff x I).mp hx,e⟩⟩
    change IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration D.q.F
    unfold IndependentRanksMultiply
    simp only [hs]
    exact h.independent
  dense := by
    intro I _ S ε hε
    obtain ⟨V, hv, he⟩ := h.density I S ε hε
    have eq : (field D.q h.gaussian).stepSubspaces = cutsOf D.q := by
      ext U
      simp only [cutsOf, eligible, GaussianGeometry.stepSubspaces, field]
    refine ⟨V, ?_, he⟩
    unfold GaussianGeometry.IsStepGenerated
    rw [eq]
    exact hv
  pl := place D h
  B_pl_eq_univ _ := rfl
  map_smul_eq_scale_padicValInt p := (h.places p).typical
  realize := D.sp
  realize_eq_pl _ _ := rfl
  isPure_and_localRank_eq_rank p := fun S => ⟨(h.places p).pure S, (h.places p).rank S⟩
  realize_directSum p := (h.places p).direct
  realize_inf_comap p := (h.places p).pullback
  map_realize_le p := (h.places p).image
  localAct := D.action
  localAct_realize p := (h.places p).move
  primeDefectBound := by
    intro J _ _ n U v S hu h0 step last
    have cuts (j : J) : U j ∈ cutsOf D.q := by
      obtain ⟨x, a, hx, e⟩ := hu j
      exact ⟨x, a, (eligible x).mpr hx, e⟩
    obtain ⟨u, hu, cost⟩ := h.product n U v S cuts h0 step last
    obtain ⟨hw, hwc⟩ := restore_identity v _ _ u (fun _ => ENNReal.toReal_nonneg) hu
    exact ⟨_, hw, by rw [hwc]; exact cost⟩
  res p := field (D.special p) (h.reductions p).gaussian
  red := D.red
  rank_red p := (h.reductions p).rank
  red_step_F p x a hx := (h.reductions p).cuts x a ((eligible x).mpr hx)
  red_act p := (h.reductions p).move
  red_directSum p := (h.reductions p).direct
  map_red_le_and_rel_le p := (h.reductions p).defect

/-- All input data are recovered, including values outside admissible labels. -/
theorem recover (h : AbsoluteShtuka.Laws.Arithmetic D) : AbsoluteShtuka.Laws.forget (pack D h) = D := rfl

theorem correspondence :
    AbsoluteShtuka.Laws.Arithmetic D ↔ ∃ A : ArithmeticGaussianGeometry, AbsoluteShtuka.Laws.forget A = D := by
  constructor
  · intro laws
    exact ⟨pack D laws, recover D laws⟩
  · rintro ⟨A, rfl⟩
    exact AbsoluteShtuka.Laws.check_laws A

/-- The matrix test on the given reductions, stated independently of the
arithmetic laws. Each eligible chain has its own table in the product law. -/
def ImageTest : Prop :=
  ∀ (p : Nat.Primes) {I J : Type} [Fintype I] [Fintype J]
    (t : Matrix J I (AlgebraicClosureZMod p)) (S : D.q.M.Sub I),
    rank (M := (D.special p).M) ((D.red p S).map (t.map fun z => z ^ (p : ℕ))) =
    rank (M := (D.special p).M) ((D.red p S).map t)

theorem marked_correspondence :
    (AbsoluteShtuka.Laws.Arithmetic D ∧ ImageTest D) ↔
      ∃ A : ArithmeticGaussianGeometry, AbsoluteShtuka.Laws.forget A = D ∧ AbsoluteShtuka.Ranks.FixedRanks A := by
  constructor
  · rintro ⟨laws, ranks⟩
    exact ⟨pack D laws, recover D laws, ranks⟩
  · rintro ⟨A, rfl, ranks⟩
    exact ⟨AbsoluteShtuka.Laws.check_laws A, ranks⟩

theorem readable_existence :
    ∃ D : AbsoluteShtuka.Laws.Data, AbsoluteShtuka.Laws.Arithmetic D ∧ ImageTest D :=
  ⟨AbsoluteShtuka.Laws.forget witness, arithmetic, image_ranks⟩

abbrev cut (t : ℝ) := (D.q.F path).step t
def Values (p : Nat.Primes) (t r : ℝ) : Prop :=
  rank (M := D.q.M) (cut D t) = r ∧
  (D.T p).localRank (D.sp p (cut D t)) = r ∧
  rank (M := (D.special p).M) (D.red p (cut D t)) = r

/-- The level is chosen before the separate data, laws and prime. -/
theorem uniform_values (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ t : ℝ, ∀ B : AbsoluteShtuka.Laws.Data, AbsoluteShtuka.Laws.Arithmetic B →
      ∀ p : Nat.Primes, Values B p t r := by
  obtain ⟨t, ht⟩ := uniform_mass r hr hr'
  exact ⟨t, fun B laws p => ht (pack B laws) p⟩

theorem half_values (laws : AbsoluteShtuka.Laws.Arithmetic D) (p : Nat.Primes) :
    Values D p 0 (1 / 2) ∧
    ¬ FiniteDimensional ℚ (cut D 0).1 ∧
    ¬ FiniteDimensional (AlgebraicClosureZMod p) (D.red p (cut D 0)).1 :=
  half_step (pack D laws) p

end AbsoluteShtuka.Correspondence
