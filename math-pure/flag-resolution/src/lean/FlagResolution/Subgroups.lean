module

public import FlagResolution.Dense
public import FlagResolution.Adaptive
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-! # The cyclic subgroup criterion and two incommensurable scales -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Set

theorem multiples (h : ℝ) : (AddSubgroup.zmultiples h : Set ℝ) = grid h := by
  rw [AddSubgroup.coe_zmultiples]
  ext a
  simp only [mem_range,zsmul_eq_mul,grid,mem_ofPred_eq]
  exact exists_congr fun _ => eq_comm

theorem cyclic_sparse (H : AddSubgroup ℝ) (c : IsAddCyclic H) :
    (closure (H : Set ℝ)).Countable := by
  obtain ⟨x,rfl⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp c
  rcases lt_trichotomy x 0 with l|rfl|r
  · rw [← AddSubgroup.zmultiples_neg,multiples]
    exact Phase.lattice_sparse (neg_pos.mpr l)
  · have e : (AddSubgroup.zmultiples (0:ℝ) : Set ℝ) = {0} := by
      ext a
      simp
    rw [e,isClosed_singleton.closure_eq]
    exact countable_singleton _
  rw [multiples]
  exact Phase.lattice_sparse r

theorem subgroup (H : AddSubgroup ℝ) :
    (∃ P : Law, P.matchesOn (flat Q) (H : Set ℝ)) ↔ IsAddCyclic H := by
  constructor
  · rintro ⟨P,e⟩
    exact H.dense_or_isCyclic.resolve_left (fun d => no_dense d P e)
  intro c
  exact ⟨_,Phase.countable_closure ℚ (cyclic_sparse H c)⟩

theorem two_scales {h t : ℝ} (p : 0 < h) (q : 0 < t) (e : Irrational (h/t)) :
    (∃ P : Law, P.matchesOn (flat Q) (grid h ∪ grid t)) ∧
      ¬ ∃ P : Law, P.matchesOn (flat Q) (AddSubgroup.closure {h,t} : Set ℝ) :=
  ⟨⟨_,Phase.union ℚ p q⟩,fun ⟨P,a⟩ => no_dense (dense_addSubgroupClosure_pair_iff.mpr e) P a⟩

end FlagResolution
