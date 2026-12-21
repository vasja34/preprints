-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem rel_scale_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_distinct_range_gt_rel hS, (T.fin _ (h_s_tendsto_mem φ (T.pow_mem ι))).2⟩)
    (T.rel_bound_trans _ _ _)

theorem e_nn_real_to_real_mono_le (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (rel_scale_ne_top hS' φ) (T.rel_bound_enn_real h _)

theorem h_s_le (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.localRank S ≤ T.localRank S' := e_nn_real_to_real_mono_le hS' h 1

theorem inr_bound_eq_s (hS : T.IsPure S) : T.pureHull S = S :=
  le_antisymm (pure_hull_le hS.1 hS le_rfl) (inr_bound_bound hS.1 hS.2.1).2.1

theorem mono_identity_le (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (mono_identity t h).trans (arithmetic_action_sum_mem_le t T.o)

theorem rel_bound_sub_carrier (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.normLeN S φ ≤ (T.rel S (T.subInProof φ S')).toReal + T.normLeN S' φ := by
  have h := T.rel_bound_trans S (T.subInProof φ S') (T.scale φ (T.o.pow ι))
  rw [subInProof, T.rel_identity] at h
  have fin : T.rel S (T.subInProof φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (rel_scale_ne_top hS φ) (T.rel_bound S le_sup_right)
  rw [normLeN, normLeN, ← ENNReal.toReal_add fin (rel_scale_ne_top hS' φ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, rel_scale_ne_top hS' φ⟩) h

theorem tendsto_gt_sub_carrier {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.IsPure (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.normLeN (A x) φ) l (𝓝 (T.normLeN S φ))) :
    T.IsPure S ∧ Tendsto (fun x => T.localRank (A x)) l (𝓝 (T.localRank S)) := by
  refine ⟨(mul_identity_direct_sum_submodules hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, h 1⟩
  exact ((h 1).const_mul φ).congr fun x => ((mul_identity_direct_sum_submodules (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm

theorem tendsto_bound_sub_carrier {A : ℕ → T.Sub ι} (hA : ∀ n, T.IsPure (A n)) (mono : Monotone A) :
    ∃ S, T.IsPure S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.localRank (A n)) atTop (𝓝 (T.localRank S)) := by
  obtain ⟨⟨hS, le, lub⟩, lim⟩ := range_gt_rel_step_rank_integrals (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun _ => (hA _).1)
    (mono.comp Nat.floor_mono) h_ss_identity_mem fun _ => (hA _).2.1
  set S := T.subLatticeSystemsAndDegrees (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have le' : ∀ n, A n ≤ S := fun n => le _ ⟨n, by simp⟩
  have ho : S ≤ T.o.pow ι := lub _ h_ss_identity_mem (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, le', h.2⟩) (tendsto_gt_sub_carrier hA hS ho fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel S (T.subInProof φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim'.const_sub (T.normLeN S φ)) tendsto_const_nhds
    (fun n => ?_) fun n => e_nn_real_to_real_mono_le hS (le' n) φ
  exact sub_le_iff_le_add'.2 (rel_bound_sub_carrier hS (hA n).1 φ)

theorem tendsto_bound_is_pure {A : ℕ → T.Sub ι} (hA : ∀ n, T.IsPure (A n)) (anti : Antitone A) :
    ∃ S, T.IsPure S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.localRank (A n)) atTop (𝓝 (T.localRank S)) := by
  obtain ⟨⟨hS, le, -⟩, lim⟩ := range_gt_rel (A := fun t : ℝ => A ⌊t⌋₊) (fun _ => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.subClosedSubmoduleSystem (Set.range fun t : ℝ => A ⌊t⌋₊)
  have le' : ∀ n, S ≤ A n := fun n => le _ ⟨n, by simp⟩
  refine (fun h => ⟨S, h.1, le', h.2⟩) (tendsto_gt_sub_carrier hA hS ((le' 0).trans (hA 0).2.1) fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel (A n) (T.subInProof φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim'.add_const (T.normLeN S φ))
    (fun n => e_nn_real_to_real_mono_le (hA n).1 (le' n) φ) fun n => rel_bound_sub_carrier (hA n).1 hS φ

variable (T ι) in
def SubCarrier : Type := {S : T.Sub ι // T.IsPure S}

def subCarrierLatticeSystemsAndDegrees (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : SubCarrier T ι := ⟨T.pureHull S, (inr_bound_bound hS ho).1⟩

instance : SemilatticeInf (SubCarrier T ι) := Subtype.semilatticeInf fun _ _ => IsPure.degree_of_le_n

theorem s_le_sub_carrier (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (subCarrierLatticeSystemsAndDegrees S hS ho).1 := (inr_bound_bound hS ho).2.1

instance : Lattice (SubCarrier T ι) where
  sup X Y := subCarrierLatticeSystemsAndDegrees (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (s_le_sub_carrier _ _)
  le_sup_right _ _ := le_sup_right.trans (s_le_sub_carrier _ _)
  sup_le X Y Z h h' := pure_hull_le ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (SubCarrier T ι))

theorem add_identity_sub_carrier (X Y : SubCarrier T ι) : T.localRank (X ⊔ Y).1 + T.localRank (X ⊓ Y).1 = T.localRank X.1 + T.localRank Y.1 := by
  have e := inr_bound_identity_step_rank_integrals X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [inr_bound_eq_s X.2, inr_bound_eq_s Y.2, inr_bound_eq_s (X.2.degree_of_le_n Y.2)] at e

theorem strict_mono_gt : StrictMono fun X : SubCarrier T ι => T.localRank X.1 := fun X Y h =>
  lt_of_not_ge fun h' => h.ne (Subtype.ext (X.2.eq_of_le_of_local_rank_ge Y.2 h.le h'))

instance : RealValuedLattice (SubCarrier T ι) where
  val X := T.localRank X.1
  val_sup_add_val_inf := add_identity_sub_carrier
  strict := strict_mono_gt
  up A h _ := (tendsto_bound_sub_carrier (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (tendsto_bound_is_pure (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def subCarrier (t : Matrix κ ι ℤ) (X : SubCarrier T ι) : SubCarrier T κ :=
  subCarrierLatticeSystemsAndDegrees (X.1.map t) (T.map_mem_C t _ X.2.1) (mono_identity_le t X.2.2.1)

theorem monotone_sub_carrier (t : Matrix κ ι ℤ) : Monotone (subCarrier (T := T) t) := fun X Y h =>
  pure_hull_le (T.map_mem_C t _ X.2.1) (subCarrier t Y).2 ((mono_identity t h).trans (s_le_sub_carrier _ _))

theorem local_rank_nullity (hS : T.IsPure S) (t : Matrix κ ι ℤ) :
    T.localRank S = T.localRank (T.pureHull (S.map t)) + T.localRank (S ⊓ Sub.comap t ⊥) := by
  have e := inr_bound_identity_direct_sum_submodules t hS.1 hS.2.1
  rwa [inr_bound_eq_s hS, inr_bound_eq_s (hS.comap_submodule_direct_sum_submodules t sub_eq_zero_direct_sum_submodules.1)] at e

theorem sub_carrier_bound (t : Matrix κ ι ℤ) (X Y : SubCarrier T ι) : RealValuedLattice.rankDistance (subCarrier t X) (subCarrier t Y) ≤ RealValuedLattice.rankDistance X Y := by
  refine RealValuedLattice.sub_le_sub_le_map_sup_le (monotone_sub_carrier t) (fun X Y h => ?_) X Y
  have h' : T.localRank (Y.1 ⊓ Sub.comap t ⊥) ≤ T.localRank (X.1 ⊓ Sub.comap t ⊥) :=
    h_s_le (X.2.comap_submodule_direct_sum_submodules t sub_eq_zero_direct_sum_submodules.1).1 (inf_le_inf_right _ h)
  change T.localRank (T.pureHull (X.1.map t)) - T.localRank (T.pureHull (Y.1.map t)) ≤ T.localRank X.1 - T.localRank Y.1
  linarith [local_rank_nullity X.2 t, local_rank_nullity Y.2 t]

end InfAssocFromRowsTheory
end ArithmeticProofFramework
