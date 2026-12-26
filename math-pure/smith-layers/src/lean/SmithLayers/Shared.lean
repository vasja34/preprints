module

public import SmithLayers.Samples
public import SmithLayers.FiveStack

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {I J : Type} [Fintype I] [Fintype J] {D : Data} (h : Arithmetic D) (p : Nat.Primes)

theorem plus_dim {K : Type} [Field K] (L : FiniteMassSubmoduleSystem.{0} K)
    (S : L.Sub I) (T : L.Sub J) :
    dim L (S.directSum T) = dim L S + dim L T := by
  apply (ENNReal.toReal_eq_toReal_iff' (dim_finite _ _)
    (ENNReal.add_ne_top.mpr ⟨dim_finite _ _,dim_finite _ _⟩)).mp
  rw [ENNReal.toReal_add (dim_finite _ _) (dim_finite _ _)]
  exact FiniteMassSubmoduleSystem.rank_direct_sum _ _

theorem common_rel (L : MeasuredSubmoduleSystem.{0} ℤ)
    (X Y : L.Sub I) (U V : L.Sub J) (a : U ≤ V) :
    L.rel (X.directSum U) (Y.directSum V) = L.rel X Y := by
  let t : Matrix I (I ⊕ J) ℤ := selImpl ℤ Sum.inl
  have e : (X.directSum U).map t = X := by
    apply Sub.ext
    intro x
    rw [show t = _ from rfl,Sub.sel_iff]
    exact ⟨fun ⟨_,b,k⟩ => k ▸ b.1,fun z => ⟨Sum.elim x 0,⟨z,U.1.zero_mem⟩,rfl⟩⟩
  conv_rhs => rw [← e, image_rel]
  apply L.rel_identity_anti
  apply Sub.ext
  intro x
  unfold t
  rw [Sub.iff_iff,Sub.iff_iff,Sub.direct_sum_submodules_iff_inl,
    Sub.direct_sum_submodules_iff_inl,Sub.comap_submodule_iff_order_on_submodules]
  exact ⟨fun b => ⟨b.1,b.2.1⟩,fun b => ⟨b.1,b.2,a b.1.2⟩⟩

theorem sum_level (n : ℕ) :
    floorAt D p (I ⊕ J) n = (floorAt D p I n).directSum (floorAt D p J n) := by
  have e : (D.T p).o.pow (I ⊕ J) = ((D.T p).o.pow I).directSum ((D.T p).o.pow J) := by
    apply Sub.ext
    intro x
    simp only [Sub.aeval_mem_submodule_fix_sub, Sub.direct_sum_submodules_iff_inl]
    exact ⟨fun a => ⟨fun i => a (.inl i),fun i => a (.inr i)⟩,
      fun a => Sum.rec a.1 a.2⟩
  rw [floorAt,e,ClosedSubmoduleSystem.direct_sum_submodules_identity_range_gt_rel _
    ClosedSubmoduleSystem.h_ss_identity_mem ClosedSubmoduleSystem.h_ss_identity_mem]
  rfl

include h
theorem common_prefix (S T : D.q.M.Sub I) (U : D.q.M.Sub J) (n : ℕ) :
    directed D p n (D.sp p (T.directSum U)) (D.sp p (S.directSum U)) =
      directed D p n (D.sp p T) (D.sp p S) := by
  rw [directed,(h.places p).direct,(h.places p).direct,sum_level p,
    ← Sub.direct_sum_submodules_identity_measured_systems,
    common_rel _ _ _ _ _ le_sup_left]
  rfl

theorem common_profile (S T : D.q.M.Sub I) (U : D.q.M.Sub J) (n : ℕ) :
    profile D p (S.directSum U) (T.directSum U) n =
      profile D p S T n + n * dim D.q.M U := by
  apply (ENNReal.add_left_inj (finite_profile h p (S.directSum U) (T.directSum U) n).2).mp
  rw [profile_balance h,common_prefix h,add_right_comm,profile_balance h,plus_dim,mul_add]

theorem common_loss (S T : D.q.M.Sub I) (U : D.q.M.Sub J) (n : ℕ)
    [DecidableEq I] [DecidableEq J] :
    cost D p n (mixed (I ⊕ J) (0:ℤ)) ((S.directSum U).directSum (T.directSum U)) =
    cost D p n (mixed I (0:ℤ)) (S.directSum T) := by
  rw [mixed_at h,mixed_at h,slot,slot,ite_eq_left rfl,ite_eq_left rfl,common_profile h,
    Sub.direct_sum_submodules_identity_order_on_submodules,inf_idem,plus_dim,mul_add,
    add_comm ((n:ℝ≥0∞) * dim D.q.M (S ⊓ T)), ← tsub_tsub, ENNReal.add_sub_cancel_right (dim_times U n)]

def three : Nat.Primes := ⟨3,by decide⟩

theorem common_check :
    let U : D.q.M.Sub Unit := ⊤
    let S := (graph D U 0).directSum U
    let T := (graph D U 27).directSum U
    dim D.q.M S = 2 ∧ dim D.q.M T = 2 ∧ dim D.q.M (S ⊓ T) = 1 ∧
    profile D three S T 4 = 7 ∧
    cost D three 4 (mixed ((Unit ⊕ Unit) ⊕ Unit) (0:ℤ)) (S.directSum T) = 3 := by
  intro U S T
  have a : dim D.q.M U = 1 := by unfold U; rw [top_mass h,Fintype.card_unit,Nat.cast_one]
  have b : padicValInt three.val 27 = 3 := prime_order three 3
  have z : dim D.q.M (⊥ : D.q.M.Sub (Unit ⊕ Unit)) = 0 := D.q.M.rel_eq_zero_of_le le_rfl
  unfold S T
  rw [common_loss h,mixed_at h,slot,ite_eq_left rfl,common_profile h,
    graph_profile h three _ _ (by decide),b,Sub.direct_sum_submodules_identity_order_on_submodules,
    graph_disjoint U (by decide : (27:ℤ) ≠ 0),inf_idem,plus_dim,plus_dim,plus_dim,graph_dim,
    graph_dim,a,z]
  norm_num

end SmithLayers.Measure
