module

public import AbsoluteShtuka.Construction.Specification

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

/-! Local intervals on the actual sorts of the arithmetic presentation. -/

variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{0} R)
  {I J : Type} [Fintype I] [Fintype J]

theorem image_rel (B : Matrix J I R) (X : M.Sub I) (H : M.Sub J) :
    M.rel (X.map B) H = M.rel X (H.comap B) := by
  rw [← M.rel_identity, M.rel_map]

theorem join_rel (X Y H : M.Sub I) :
    M.rel (X ⊔ Y) H = M.rel X H + M.rel Y (X ⊔ H) := by
  rw [← M.rel_identity (X ⊔ Y), sup_comm X, sup_assoc,
    M.rel_add (show H ≤ X ⊔ H from le_sup_right) le_sup_right,
    M.rel_identity, M.rel_identity, add_comm]

theorem meet_rel (X Y H : M.Sub I) :
    M.rel X (Y ⊓ H) = M.rel X Y + M.rel (X ⊓ Y) H := by
  rw [← M.rel_inf X (Y ⊓ H), ← inf_assoc,
    M.rel_add inf_le_left inf_le_left, M.rel_inf, M.rel_inf]

theorem cut_rel {X Y : M.Sub I} (le : Y ≤ X) (H : M.Sub I) :
    M.rel (X ⊔ H) (Y ⊔ H) + M.rel Y H = M.rel X H := by
  rw [← M.rel_identity Y H, ← M.rel_add le_sup_right (sup_le_sup_right le H),
    M.rel_identity]

/-- Scalar matrix with the same internal coordinates on source and target. -/
def mulId (I : Type) [DecidableEq I] (r : R) : Matrix I I R := r • (1 : Matrix I I R)

theorem act_scalar_identity [DecidableEq I] {W : Type} [AddCommGroup W] [Module R W]
    (q : R) (y : I → W) : arithmeticAction W (mulId I q) y = q • y := by
  rw [mulId, act_identity, arithmetic_action_eq_eval]

omit [Fintype I] in
theorem cast_scalar_identity [DecidableEq I] (K : Type) [CommRing K] (q : ℤ) :
    intMatrixCast K (mulId I q) = mulId I (q : K) := by
  ext i j
  by_cases h : i = j <;> simp only [mulId, intMatrixCast, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, h, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, Int.cast_zero]

theorem scalar_preimage [DecidableEq I] {K : Type} [Field K]
    {L : SubmoduleSystem.{0} K} (P : L.Sub I) (q : K) (hq : q ≠ 0) :
    P.comap (mulId I q) = P := by
  apply Sub.ext
  intro y
  rw [Sub.submodule_system_iff_arithmetic_action, act_scalar_identity]
  exact P.1.smul_mem_iff hq

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)

def specialization : SpecializationData D.q.M (D.T p) where
  specialize := D.sp p
  pure S := ⟨(h.places p).pure S, (h.places p).rank S⟩
  specialize_direct_sum := (h.places p).direct
  comap := (h.places p).pullback
  map := (h.places p).image

include h in
theorem sp_top : D.sp p (⊤ : D.q.M.Sub I) = (D.T p).o.pow I :=
  (specialization h p).realize_top h.gaussian.mass

include h in
theorem sp_zero : D.sp p (⊥ : D.q.M.Sub I) = ⊥ :=
  (specialization h p).sub_eq_bot

include h in
theorem saturated [DecidableEq I] (S : D.q.M.Sub I) (q : ℤ) (nq : q ≠ 0) :
    (D.T p).o.pow I ⊓ (D.sp p S).comap (mulId I q) = D.sp p S := by
  rw [← sp_top h, ← (h.places p).pullback, cast_scalar_identity, scalar_preimage S _
    (Int.cast_ne_zero.mpr nq), top_inf_eq]

def floorAt (D : Data) (p : Nat.Primes) (I : Type) [Fintype I] (n : ℕ) :=
  (D.T p).scale n ((D.T p).o.pow I)

def directed (D : Data) (p : Nat.Primes) (n : ℕ) (Q P : (D.T p).Sub I) : ℝ≥0∞ :=
  (D.T p).rel Q (P ⊔ floorAt D p I n)

def full (D : Data) (p : Nat.Primes) (B : Matrix J I ℤ) (S : D.q.M.Sub I) :=
  (D.T p).rel (D.sp p (S.map (intMatrixCast ℚ B))) ((D.sp p S).map B)

def cost (D : Data) (p : Nat.Primes) (n : ℕ) (B : Matrix J I ℤ) (S : D.q.M.Sub I) :=
  (D.T p).rel (D.sp p (S.map (intMatrixCast ℚ B)) ⊔ floorAt D p J n)
    ((D.sp p S).map B ⊔ floorAt D p J n)

def gap (D : Data) (p : Nat.Primes) (B : Matrix J I ℤ) (S : D.q.M.Sub I) :=
  (D.special p).M.rel (D.red p (S.map (intMatrixCast ℚ B)))
    ((D.red p S).map (intMatrixCast (AlgebraicClosureZMod p) B))

include h in
theorem full_limit (B : Matrix J I ℤ) (S : D.q.M.Sub I) :
    full D p B S = ⨆ n, cost D p n B S := by
  unfold full
  rw [(D.T p).rel_eq_iSup_rel_sup_scale _ ((h.places p).pure _).1 _
    ((D.T p).map_mem_C B _ ((h.places p).pure _).1),
    sup_eq_left.mpr ((h.places p).image B S)]
  rfl

/-- Extended rational dimension, finite in every arity. -/
def dim {K : Type} [Field K] (L : FiniteMassSubmoduleSystem.{0} K) (S : L.Sub I) :=
  L.rel S ⊥

theorem dim_finite {K : Type} [Field K] (L : FiniteMassSubmoduleSystem.{0} K)
    (S : L.Sub I) : dim L S ≠ ∞ :=
  FiniteMassSubmoduleSystem.rel_distinct _ _

include h in
theorem above (S : D.q.M.Sub I) (n : ℕ) :
    (D.T p).rel (D.sp p S) (floorAt D p I n) = n * dim D.q.M S := by
  have pure : (D.T p).IsPure (D.sp p S) := (h.places p).pure S
  rw [floorAt, ← (D.T p).rel_inf, pure.2.2 _ (Nat.cast_nonneg n),
    pure.rel_eq_enn_real (Nat.cast_nonneg n),
    show (D.T p).localRank (D.sp p S) = (dim D.q.M S).toReal from (h.places p).rank S,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (dim_finite _ _)]

include h in
theorem balance (B : Matrix J I ℤ) (S : D.q.M.Sub I) (n : ℕ) :
    cost D p n B S + (D.T p).rel ((D.sp p S).map B) (floorAt D p J n) =
      n * dim D.q.M (S.map (intMatrixCast ℚ B)) :=
  (cut_rel _ ((h.places p).image B S) _).trans (above h p _ n)

include h in
theorem reduction_dim (S : D.q.M.Sub I) :
    dim (D.special p).M (D.red p S) = dim D.q.M S := by
  rw [← ENNReal.ofReal_toReal (dim_finite _ _), ← ENNReal.ofReal_toReal (dim_finite D.q.M S)]
  exact congrArg ENNReal.ofReal ((h.reductions p).rank S)

include h in
theorem gap_balance (B : Matrix J I ℤ) (S : D.q.M.Sub I) :
    gap D p B S + dim (D.special p).M ((D.red p S).map (intMatrixCast _ B)) =
      dim D.q.M (S.map (intMatrixCast ℚ B)) := by
  rw [← reduction_dim h p, dim, dim, gap,
    ← (D.special p).M.rel_add bot_le ((h.reductions p).defect B S).1]

end SmithLayers.Measure
