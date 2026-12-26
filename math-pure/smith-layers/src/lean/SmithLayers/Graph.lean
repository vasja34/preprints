module

public import SmithLayers.Retraction

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)
  {I : Type} [Fintype I] [DecidableEq I]

def graph (D : Data) (U : D.q.M.Sub I) (a : ℤ) :=
  U.map (intMatrixCast ℚ (slope I a))

theorem graph_dim (U : D.q.M.Sub I) (a : ℤ) :
    dim D.q.M (graph D U a) = dim D.q.M U :=
  split_dim _ ((slope_split a).cast ℚ) U

theorem graph_horizontal (U : D.q.M.Sub I) :
    graph D U 0 = U.directSum (⊥ : D.q.M.Sub I) := by
  rw [graph, slope_cast, Int.cast_zero, horizontal]

theorem graph_disjoint (U : D.q.M.Sub I) {a : ℤ} (e : a ≠ 0) :
    graph D U 0 ⊓ graph D U a = ⊥ := by
  rw [inf_comm, graph_horizontal, graph, slope_cast,
    ← Sub.map_inf_comap, slope_pre, scalar_preimage _ _ (Int.cast_ne_zero.mpr e),
    bot_inf_eq, inf_bot_eq, Sub.sub_eq_bot_submodule_system]

include h

theorem graph_local (U : D.q.M.Sub I) (a : ℤ) :
    D.sp p (graph D U a) = (D.sp p U).map (slope I a) :=
  sp_split h p (slope_split a) U

theorem graph_reduced (U : D.q.M.Sub I) (a : ℤ) (d : (p.val : ℤ) ∣ a) :
    D.red p (graph D U a) = D.red p (graph D U 0) := by
  rw [graph, graph, red_split h p (slope_split a), red_split h p (slope_split 0),
    slope_cast, slope_cast, (CharP.intCast_eq_zero_iff _ p.val a).mpr d, Int.cast_zero]

theorem graph_reading (U : D.q.M.Sub I) (a : ℤ) (n : ℕ) :
    directed D p n (D.sp p (graph D U a)) (D.sp p (graph D U 0)) =
      (D.T p).rel ((D.sp p U).map (mulId I a)) (floorAt D p I n) := by
  rw [directed, graph_local h p U a, graph_local h p U 0, horizontal, sum_floor,
    ← Sub.direct_sum_submodules_identity_measured_systems, bot_sup_eq,
    image_rel, slope_pre, image_rel]
  rw [← (D.T p).rel_inf _ (_ ⊓ _), inf_comm ((floorAt D p I n).comap _),
    ← inf_assoc, inf_eq_left.mpr (show D.sp p U ≤ D.sp p U ⊔ floorAt D p I n from le_sup_left), (D.T p).rel_inf]

theorem graph_depth (U : D.q.M.Sub I) (a : ℤ) (nz : a ≠ 0) (n : ℕ) :
    directed D p n (D.sp p (graph D U a)) (D.sp p (graph D U 0)) =
      (↑(n - padicValInt p.val a) : ℝ≥0∞) * dim D.q.M U := by
  rw [graph_reading h, image_rel, ← (D.T p).rel_inf,
    scalar_cut h p U a nz n, ← ((h.places p).pure U).2.2 _ (Nat.cast_nonneg _),
    (D.T p).rel_inf]
  exact above h p _ _

theorem graph_profile (U : D.q.M.Sub I) (a : ℤ) (nz : a ≠ 0) (n : ℕ) :
    profile D p (graph D U 0) (graph D U a) n =
      (↑(min n (padicValInt p.val a)) : ℝ≥0∞) * dim D.q.M U := by
  apply (ENNReal.add_left_inj (finite_profile h p (graph D U 0) (graph D U a) n).2).mp
  rw [profile_balance h, graph_depth h p U a nz, graph_dim, add_comm,
    ← add_mul, ← Nat.cast_add, Nat.sub_add_min_cancel]

theorem graphs_in_block (U : D.q.M.Sub I) (e k : ℕ) :
    full D p (mixed (I ⊕ I) ((p.val : ℤ) ^ e))
      ((graph D U 0).directSum (graph D U ((p.val : ℤ)^k))) =
      (min e k : ℕ) * dim D.q.M U := by
  rw [block_full h p _ _ _ (prime_nonzero p e),
    graph_profile h p U _ (prime_nonzero p k), prime_order, prime_order]

end SmithLayers.Measure
