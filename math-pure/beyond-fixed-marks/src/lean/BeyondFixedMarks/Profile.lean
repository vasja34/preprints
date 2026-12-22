module

public import BeyondFixedMarks.Shifts

@[expose] public section

/-! At a fixed scale the cost profile records exactly one submodule and one number. -/

noncomputable section
namespace BeyondFixedMarks.Local
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A : ArithmeticGaussianGeometry} {p : Nat.Primes} {i : Type} [Fintype i]
  {X Y Z : (place A p).Sub i}

def visible (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) (X : (place A p).Sub i) :=
  tube A p n X ⊓ ceilingAt A p i w

theorem through (V : (place A p).Sub i) {B : (place A p).Sub i} (b : Z ≤ B) :
    (place A p).rel V Z = (place A p).rel V B + (place A p).rel (V ⊓ B) Z := by
  let T := place A p
  have q : V ⊓ Z ≤ V ⊓ B := inf_le_inf_left _ b
  have h : (V ⊓ B) ⊓ Z = V ⊓ Z := by rw [inf_assoc,inf_eq_right.mpr b]
  rw [← T.rel_inf V Z, T.rel_add q inf_le_left,T.rel_inf V B,← h,T.rel_inf]

theorem ceiling_test (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n w : ℕ) :
    destination A p n w (Presentation.shifted p 0 (RankComparison.full i)) =
      ceilingAt A p i w := by
  rw [ceilingAt,destination,test,Presentation.unit,Nat.cast_zero,s_identity h_ss_identity_mem]
  have f : floorAt A p i (n+w) ≤ (place A p).o.pow i :=
    (place A p).scale_le _ (Nat.cast_nonneg _) _ h_ss_identity_mem
  exact congrArg _ (sup_eq_left.mpr f)

theorem approach (n w : ℕ) (a : Near A p (tube A p n Y)) :
    ∃ u : ℕ → Presentation i,
      Tendsto (fun k => destination A p n w (u k)) atTop (𝓝 (visible A p n w Y)) := by
  obtain ⟨x,t⟩ := a
  have f : floorAt A p i n ≤ ceilingAt A p i w :=
    sub_add_cancel_sub_nonneg_le ((neg_nonpos.mpr (Nat.cast_nonneg w)).trans (Nat.cast_nonneg n))
      h_ss_identity_mem
  have e := tendsto_gt_inst_complete_space_sub t (tendsto_const_nhds (x := ceilingAt A p i w))
  have q := Both.sup_lim e (tendsto_const_nhds (x := floorAt A p i n))
  rw [sup_eq_left.mpr (show floorAt A p i n ≤ tube A p n Y ⊓ ceilingAt A p i w from
    le_inf le_sup_right f)] at q
  exact ⟨fun k => clippedAt p w (x k), q.congr fun k => (clipped_eq _ _ _ _ _).symm⟩

theorem at_ceiling (X : (place A p).Sub i) (n w : ℕ) (a : Near A p (tube A p n Y)) :
    (⨆ U, excess A p X Y n w U) =
      (place A p).rel (tube A p n X) (visible A p n w Y) -
      (place A p).rel (tube A p n Y) (ceilingAt A p i w) := by
  let T := place A p
  let V := tube A p n X
  let W := tube A p n Y
  let Q := visible A p n w Y
  let B := ceilingAt A p i w
  let s := ⨆ U, excess A p X Y n w U
  refine le_antisymm (iSup_le fun U => ?_) (tsub_le_iff_right.mpr ?_)
  · let Z := destination A p n w U
    rw [excess, ← shifted_cost X n w U, ← shifted_cost Y n w U,
      through W (range_at A p n w U).2]
    apply tsub_le_iff_right.mpr
    rw [← add_assoc]
    exact (T.rel_bound_trans V Q Z).trans (add_le_add_left le_tsub_add _)
  · obtain ⟨u,t⟩ := approach n w a
    have d : Tendsto (fun k => edist Q (destination A p n w (u k))) atTop (𝓝 0) := by
      simpa only [Q,edist_self] using (tendsto_const_nhds (x := Q)).edist t
    have e : Tendsto (fun k => (s + T.rel W B) + edist Q (destination A p n w (u k)))
        atTop (𝓝 (s + T.rel W B)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := s + T.rel W B)).add d
    apply ge_of_tendsto' e
    intro k
    let Z := destination A p n w (u k)
    have h : excess A p X Y n w (u k) ≤ s := le_iSup _ _
    rw [excess,← shifted_cost X n w (u k),← shifted_cost Y n w (u k),
      through W (range_at A p n w (u k)).2] at h
    rw [edist_eq_rel,← add_assoc,add_assoc s]
    exact (T.rel_bound_trans V Z Q).trans (add_le_add_left (tsub_le_iff_right.mp h) _)

theorem visible_le (n w : ℕ) (x : Near A p (tube A p n X)) (y : Near A p (tube A p n Y))
    (h : ∀ U, (place A p).rel X (destination A p n w U) =
        (place A p).rel Y (destination A p n w U))
    (d : (place A p).rel (tube A p n X) (ceilingAt A p i w) =
        (place A p).rel (tube A p n Y) (ceilingAt A p i w)) :
    visible A p n w X ≤ visible A p n w Y := by
  let T := place A p
  let B := ceilingAt A p i w
  have b : B ∈ T.L i := h_s_tendsto_mem _ (T.pow_mem i)
  have low : (⨆ U, excess A p X Y n w U) = 0 := by
    apply le_antisymm _ bot_le
    exact iSup_le fun U => tsub_eq_zero_iff_le.mpr (h U).le |>.le
  rw [at_ceiling X n w y, tsub_eq_zero_iff_le, ← d, through (tube A p n X)
    (show visible A p n w Y ≤ B from inf_le_right)] at low
  apply T.strict
  exact le_antisymm (ENNReal.le_of_add_le_add_left (rel_distinct_s_membership x.lat b)
    (by rw [add_zero]; exact low)) bot_le

theorem profile (n w : ℕ) (x : Near A p (tube A p n X)) (y : Near A p (tube A p n Y)) :
    (∀ U, (place A p).rel X (destination A p n w U) =
        (place A p).rel Y (destination A p n w U)) ↔
    visible A p n w X = visible A p n w Y ∧
    (place A p).rel (tube A p n X) (ceilingAt A p i w) =
      (place A p).rel (tube A p n Y) (ceilingAt A p i w) := by
  constructor
  · intro h
    have d := h (Presentation.shifted p 0 (RankComparison.full i))
    rw [← shifted_cost X,← shifted_cost Y,ceiling_test] at d
    exact ⟨le_antisymm (visible_le n w x y h d)
      (visible_le n w y x (fun U => (h U).symm) d.symm),d⟩
  · rintro ⟨e,d⟩ U
    unfold visible at e
    rw [← shifted_cost X,← shifted_cost Y,through _ (range_at A p n w U).2,
      through (tube A p n Y) (range_at A p n w U).2,e,d]

theorem order_all (z : X ∈ (place A p).C i) (Y : Window A p i) :
    X ≤ Y.val ↔ ∀ n w (U : Presentation i),
      (place A p).rel X (destination A p n w U) ≤
        (place A p).rel Y.val (destination A p n w U) := by
  constructor
  · intro l n w U
    exact (place A p).rel_bound_enn_real l _
  · intro g
    apply (place A p).strict
    rw [unrestricted z Y]
    exact le_antisymm (iSup_le fun n => iSup_le fun w => iSup_le fun U =>
      (tsub_eq_zero_iff_le.mpr (g n w U)).le) bot_le

end BeyondFixedMarks.Local

