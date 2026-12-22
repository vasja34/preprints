module

public import BeyondFixedMarks.Projection

@[expose] public section

noncomputable section
namespace BeyondFixedMarks.Local
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {X Y : (place A p).Sub i}

def Accessible (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X : (place A p).Sub i) : Prop :=
  ∀ n : ℕ, ∃ u : ℕ → Presentation i, Tendsto (fun k => test A p n (u k)) atTop (𝓝 (tube A p n X))

theorem approximate (h : X ≤ (place A p).o.pow i) (n : ℕ) (a : Near A p (tube A p n X)) :
    ∃ u : ℕ → Presentation i, Tendsto (fun k => test A p n (u k)) atTop (𝓝 (tube A p n X)) := by
  obtain ⟨u,t⟩ := a
  have l : floorAt A p i n ≤ tube A p n X := le_sup_right
  have b : tube A p n X ≤ (place A p).o.pow i :=
    sup_le h ((place A p).scale_le _ (Nat.cast_nonneg n) _ h_ss_identity_mem)
  have c := EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_inst_complete_space_sub t
    (tendsto_const_nhds (x := (place A p).o.pow i))
  have k := Both.sup_lim c (tendsto_const_nhds (x := floorAt A p i n))
  rw [inf_eq_left.mpr b,sup_eq_left.mpr l] at k
  refine ⟨fun j => project p (u j),k.congr fun j => ?_⟩
  rw [test,project_eq]
  rfl

theorem domain (h : X ≤ (place A p).o.pow i) :
    (∀ n : ℕ, Near A p (tube A p n X)) ↔ Accessible A p X := by
  refine ⟨fun a n => approximate h n (a n),?_⟩
  intro a n
  obtain ⟨u,t⟩ := a n
  exact ⟨fun j => as_word n (u j),t.congr fun j => (word_eq _ _ _ _).symm⟩

theorem clip (X : (place A p).Sub i) (n : ℕ) (U : Presentation i) :
    (place A p).rel (tube A p n X) (test A p n U) = (place A p).rel X (test A p n U) := by
  rw [tube,subInProof,sup_comm]
  exact (place A p).rel_identity_trans (base_range A p n U).1 X

theorem finite (z : X ∈ (place A p).C i) (n : ℕ) (U : Presentation i) :
    (place A p).rel X (test A p n U) ≠ ∞ := by
  rw [← clip X n U]
  exact rel_distinct_s_membership (isom_mem _ z) (test_lattice _ _ _ _)

def difference (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X Y : (place A p).Sub i)
    (n : ℕ) (U : Presentation i) : ℝ≥0∞ :=
  (place A p).rel X (test A p n U) - (place A p).rel Y (test A p n U)

theorem estimate (X Y : (place A p).Sub i) (n : ℕ) (U : Presentation i) :
    difference A p X Y n U ≤ (place A p).rel (tube A p n X) (tube A p n Y) ∧
    (place A p).rel (tube A p n X) (tube A p n Y) ≤
      difference A p X Y n U + edist (tube A p n Y) (test A p n U) := by
  let T := place A p
  let V := tube A p n X
  let W := tube A p n Y
  let Z := test A p n U
  rw [difference,← clip X n U,← clip Y n U]
  refine ⟨tsub_le_iff_right.mpr (T.rel_bound_trans V W Z),?_⟩
  change T.rel V W ≤ (T.rel V Z - T.rel W Z) + (T.rel W Z + T.rel Z W)
  rw [← add_assoc]
  exact (T.rel_bound_trans V Z W).trans (add_le_add_left le_tsub_add _)

theorem recover (X : (place A p).Sub i) (h : Y ≤ (place A p).o.pow i)
    (a : ∀ n : ℕ, Near A p (tube A p n Y)) (n : ℕ) :
    (place A p).rel (tube A p n X) (tube A p n Y) = ⨆ U, difference A p X Y n U := by
  obtain ⟨u,t⟩ := (domain h).mp a n
  let b := ⨆ U, difference A p X Y n U
  have d : Tendsto (fun k => edist (tube A p n Y) (test A p n (u k))) atTop (𝓝 0) := by
    simpa only [edist_self] using (tendsto_const_nhds (x := tube A p n Y)).edist t
  have e : Tendsto (fun k => b + edist (tube A p n Y) (test A p n (u k))) atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add d
  refine le_antisymm (ge_of_tendsto' e fun k => ?_) (iSup_le fun U => (estimate X Y n U).1)
  exact (estimate X Y n (u k)).2.trans (add_le_add_left (le_iSup _ (u k)) _)

theorem all_depths (z : X ∈ (place A p).C i) (Y : Window A p i)
    (h : Y.val ≤ (place A p).o.pow i) :
    (place A p).rel X Y.val = ⨆ n, ⨆ U, difference A p X Y.val n U := by
  rw [StrictSupLeSupRightTheory.rel_identity_shift_add_bot_mem z Y.property.1]
  exact iSup_congr (recover X h Y.property.2)

theorem order_iff (z : X ∈ (place A p).C i) (Y : Window A p i)
    (h : Y.val ≤ (place A p).o.pow i) :
    X ≤ Y.val ↔ ∀ n (U : Presentation i),
      (place A p).rel X (test A p n U) ≤ (place A p).rel Y.val (test A p n U) := by
  constructor
  · intro l n U
    apply le_trans ((place A p).rel_bound_trans _ Y.val _)
    rw [(place A p).rel_eq_zero_of_le l,zero_add]
  · intro g
    apply (place A p).strict
    rw [all_depths z Y h]
    exact le_antisymm (iSup_le fun n => iSup_le fun U => (tsub_eq_zero_iff_le.mpr (g n U)).le) bot_le

end BeyondFixedMarks.Local
