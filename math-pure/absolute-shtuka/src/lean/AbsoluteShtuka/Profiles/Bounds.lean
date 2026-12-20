module

public import AbsoluteShtuka.Realization.OmegaPrime
public import AbsoluteShtuka.Results.Mass
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubSubmoduleSystem

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem Filter Topology AbsoluteShtuka.Realization
open scoped ENNReal

abbrev Space := CompleteMeasuredSubmoduleSystem.{0} ℤ
abbrev ker (M : SubmoduleSystem.{0} ℤ) (p : Nat.Primes) : M.Sub Unit :=
  (⊥ : M.Sub Unit).comap (disc p)

/-- The law for multiplication by p controls every member of C. -/
theorem clean_scalar (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X : (A.pl p).T.Sub Unit)
    (h : X ∈ (A.pl p).T.C Unit) (q : ℤ) (e : q ≠ 0) :
    X ⊓ (⊥ : (A.pl p).T.Sub Unit).comap (q • (1 : Matrix Unit Unit ℤ)) = ⊥ := by
  let T := (A.pl p).T
  let t := q • (1 : Matrix Unit Unit ℤ)
  have c := T.inf_comap_mem_C t X h ⊥ (T.bot_mem' Unit)
  have a := A.map_smul_eq_scale_padicValInt p _ c q e
  apply le_bot_iff.mp
  apply (ClosedSubmoduleSystem.monotone_in_proof (padicValInt p q) c (T.bot_mem' Unit)).mp
  rw [ClosedSubmoduleSystem.sub_eq_bot_range_gt_rel, ← a]
  exact (Sub.galois_connection_sub_order_on_submodules t).le_iff_le.mpr inf_le_right

theorem no_inner_kernel (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X : (A.pl p).T.Sub Unit)
    (h : X ∈ (A.pl p).T.C Unit) : X ⊓ ker (A.pl p).T.toSubmoduleSystem p = ⊥ :=
  clean_scalar A p X h _ (Int.natCast_ne_zero.mpr p.2.ne_zero)

structure Bound (T : ClosedSubmoduleSystem) (p : Nat.Primes) where
  M : Space
  d : T.toSubmoduleSystem.Hom M.toSubmoduleSystem
  iso : ∀ {i} [Fintype i] (X Y : T.Sub i), M.rel (d.app _ X) (d.app _ Y) = T.rel X Y
  U : M.toSubmoduleSystem.Sub Unit
  covers : ∀ {i} [Fintype i] (X : T.Sub i), X ∈ T.C i → d.app i X ≤ U.pow i
  regular : ∀ q : ℤ, q ≠ 0 →
    U ⊓ (⊥ : M.toSubmoduleSystem.Sub Unit).comap (q • (1 : Matrix Unit Unit ℤ)) = ⊥
  scalarLength : ∀ q : ℤ, q ≠ 0 →
    M.rel U (U.map (q • (1 : Matrix Unit Unit ℤ))) = padicValInt p q

theorem Bound.length {T : ClosedSubmoduleSystem} {p} (b : Bound T p) :
    b.M.rel b.U (b.U.map (disc p)) = 1 := by
  let : Fact p.val.Prime := ⟨p.2⟩
  rw [disc, b.scalarLength _ (Int.natCast_ne_zero.mpr p.2.ne_zero), padicValInt_self, Nat.cast_one]

theorem Bound.clean {T : ClosedSubmoduleSystem} {p} (b : Bound T p) : b.U ⊓ ker b.M.toSubmoduleSystem p = ⊥ :=
  b.regular _ (Int.natCast_ne_zero.mpr p.2.ne_zero)

theorem uniform_bound (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Nonempty (Bound (A.pl p).T p) := by
  let T := (A.pl p).T
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have cofinal : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨M,φ,_,lim⟩ := FiniteMassSubmoduleSystem.surjective_gt_rel l (fun _ => T.toMeasuredSubmoduleSystem)
    ⟨fun n => Set.Ici n,fun n => cofinal (eventually_ge_atTop n),
      Set.eq_empty_of_forall_notMem fun n h => Nat.not_succ_le_self n (Set.mem_iInter.mp h (n+1))⟩
  let d := φ.comp (Hom.productHom (N:=fun _ : ℕ => T.toSubmoduleSystem) (fun _ => Hom.idImpl _))
  let V (n : ℕ) := T.scale (-(n:ℝ)) T.o
  let U := φ.app Unit (productSubmodulesSub V)
  have e {i} [Fintype i] (X Y : T.Sub i) : M.rel (d.app i X) (d.app i Y) = T.rel X Y :=
    tendsto_nhds_unique (lim i (fun _ => X) (fun _ => Y)) tendsto_const_nhds
  refine ⟨M,d,e,U,?_,?_,?_⟩
  · intro i _ X h
    have c : T.o ∈ T.C Unit := by simpa only [Sub.n_identity] using (h_ss_identity_mem (T:=T) (ι:=Unit))
    have big : U.pow i = φ.app i (productSubmodulesSub (M:=fun _ : ℕ => T.toSubmoduleSystem)
        (fun n => T.scale (-(n:ℝ)) (T.o.pow i))) := by
      unfold U; rw [← φ.app_identity_measured_systems]
      congr 1
      apply Sub.ext
      intro x
      simp only [Sub.aeval_mem_submodule_fix_sub,iff_submodule_mem_i_inf_product_submodules,ClosedSubmoduleSystem.univ_identity_sup_identity_eq _ c,V]
      exact forall_comm
    have t := (T.tails _ (T.sup_scale_mem_L 0 X h)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have z : Tendsto (fun n : ℕ => T.rel X (T.scale (-(n:ℝ)) (T.o.pow i))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le)
        fun _ => (T.rel_bound_enn_real le_sup_left _).trans le_self_add
    apply M.strict
    rw [big]
    exact tendsto_nhds_unique (lim i (fun _ => X) (fun n => T.scale (-(n:ℝ)) (T.o.pow i)))
      (z.mono_left cofinal)
  · intro q hq
    let t := q • (1 : Matrix Unit Unit ℤ)
    have c : T.o ∈ T.C Unit := by simpa only [Sub.n_identity] using (h_ss_identity_mem (T:=T) (ι:=Unit))
    have eq : (V ⊓ fun _ : ℕ => (⊥ : T.Sub Unit).comap t) = ⊥ := by
      funext n
      exact clean_scalar A p (V n) (T.scale_mem_C _ _ c) q hq
    change φ.app Unit (productSubmodulesSub V) ⊓ (⊥ : M.toSubmoduleSystem.Sub Unit).comap t = ⊥
    have k : φ.app Unit (productSubmodulesSub (M:=fun _ : ℕ => T.toSubmoduleSystem) (fun _ => (⊥ : T.Sub Unit).comap t)) =
        (⊥ : M.toSubmoduleSystem.Sub Unit).comap t := by
      change d.app Unit ((⊥ : T.Sub Unit).comap t) = _
      rw [Hom.app_comap,Hom.app_eq_bot]
    rw [← k,← φ.app_identity,← map_inf_sub_eq,eq,sub_eq_bot_product_submodules,φ.app_eq_bot]

  · intro q hq
    let t := q • (1 : Matrix Unit Unit ℤ)
    have h := lim Unit V (fun n => (V n).map t)
    rw [sub_theore_gt,φ.app_map] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
    have c : T.o ∈ T.C Unit := by simpa only [Sub.n_identity] using (h_ss_identity_mem (T:=T) (ι:=Unit))
    change (padicValInt p q : ℝ≥0∞) = T.rel (T.scale _ T.o) ((T.scale _ T.o).map t)
    rw [← ClosedSubmoduleSystem.map_matrix_eq_units _ _ c,ClosedSubmoduleSystem.rel_eq_enn_real _ c (T.map_mem_C _ _ c)]
    have z := SubalgebraIsFractionRingCondition.rel_scale_eq_card_mul (T:=T) (ι:=Unit)
      (Nat.cast_nonneg (α:=ℝ) (padicValInt p q))
    rw [Sub.n_identity] at z
    rw [show T.o.map t = T.scale (padicValInt p q) T.o from A.map_smul_eq_scale_padicValInt p _ c q hq]
    simpa using z.symm

#print axioms Bound.length
#print axioms clean_scalar
#print axioms no_inner_kernel
#print axioms uniform_bound
end AbsoluteShtuka.Profiles
