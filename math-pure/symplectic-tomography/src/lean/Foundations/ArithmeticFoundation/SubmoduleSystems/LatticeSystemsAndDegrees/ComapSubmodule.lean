-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def cardEqLinearMap (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev SingleIdentityCondition : Type u := ∀ q, M.W ⧸ cardEqLinearMap P q

def transitionMapImpl (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → SingleIdentityCondition P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjective_transition_map : Function.Surjective (transitionMapImpl P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (cardEqLinearMap P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def submoduleComapSubmodule (A : ℕ → M.Sub ι) : Submodule R (ι → SingleIdentityCondition P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (transitionMapImpl P ι)

theorem transition_map_mem_submodule {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : transitionMapImpl P ι y ∈ submoduleComapSubmodule P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem arithmetic_action_eq_transition_map (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    arithmeticAction (SingleIdentityCondition P) t (transitionMapImpl P ι y) = transitionMapImpl P κ fun q => arithmeticAction M.W t (y q) := by
  funext k q
  simp only [arithmetic_action_eq_sum, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (cardEqLinearMap P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem transition_map_iff_sub {y z : ℕ → ι → M.W} : transitionMapImpl P ι y = transitionMapImpl P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, aeval_mem_submodule_fix_sub]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem transition_map_iff_comap_submodule {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    transitionMapImpl P ι y ∈ submoduleComapSubmodule P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact add_iff_s_identity.2 ⟨z q, hz q trivial, _, (transition_map_iff_sub P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => add_iff_s_identity.1 (h q)
    refine ⟨a, fun q _ => ha q, ((transition_map_iff_sub P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem submodule_iff_comap_submodule {A B : ℕ → M.Sub ι} : submoduleComapSubmodule P A ≤ submoduleComapSubmodule P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (transition_map_iff_comap_submodule P).1 (h (transition_map_mem_submodule P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (transition_map_iff_comap_submodule P).2 fun q => h q (hy q trivial)

theorem submodule_identity_comap_submodule (A : ℕ → M.Sub ι) : submoduleComapSubmodule P (fun q => A q ⊔ (P q).pow ι) = submoduleComapSubmodule P A :=
  le_antisymm ((submodule_iff_comap_submodule P).2 fun _ => le_rfl) ((submodule_iff_comap_submodule P).2 fun _ => le_sup_left.trans le_sup_left)

theorem submodule_eq_bot : submoduleComapSubmodule P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.sub_iff_s_identity.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem submodule_identity_comap_submodule_lattice_systems_and_degrees' (A B : ℕ → M.Sub ι) : submoduleComapSubmodule P (fun q => A q ⊔ B q) = submoduleComapSubmodule P A ⊔ submoduleComapSubmodule P B := by
  refine le_antisymm ?_ (sup_le ((submodule_iff_comap_submodule P).2 fun _ => le_sup_left.trans le_sup_left)
    ((submodule_iff_comap_submodule P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => add_iff_s_identity.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (transition_map_mem_submodule P ha) (transition_map_mem_submodule P hb)

theorem submodule_identity_comap_submodule_lattice_systems_and_degrees (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    submoduleComapSubmodule P (fun q => (A q).map t) = (submoduleComapSubmodule P A).map (arithmeticAction (SingleIdentityCondition P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => spec_iff_top.1 (hy q trivial)
    exact ⟨_, transition_map_mem_submodule P ha, by rw [arithmetic_action_eq_transition_map, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [arithmetic_action_eq_transition_map]
    exact transition_map_mem_submodule P fun q => ⟨_, hy q trivial, rfl⟩

structure SubAntiAntitoneTowData (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem SubAntiAntitoneTowData.lim_identity_antitone_lim (hA : SubAntiAntitoneTowData P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem SubAntiAntitoneTowData.degree_of_le_n (hA : SubAntiAntitoneTowData P A) (hB : SubAntiAntitoneTowData P B) : SubAntiAntitoneTowData P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem SubAntiAntitoneTowData.comap_submodule (t : Matrix κ ι R) (hC : SubAntiAntitoneTowData P C) : SubAntiAntitoneTowData P fun q => (C q).comap t :=
  ⟨fun _ _ h => monotone_setoid t (hC.anti h), fun q => comap_submodule_iff.1 ((arithmetic_action_sum_mem_le t _).trans (hC.ge q))⟩

theorem sup_le_sup_span_bound_gt (hP : Antitone P) (hA : Antitone A) : SubAntiAntitoneTowData P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (span_bound_left (hP h)), fun _ => le_sup_right⟩

theorem submodule_identity_degree_of_le_n (hA : SubAntiAntitoneTowData P A) (hB : SubAntiAntitoneTowData P B) :
    submoduleComapSubmodule P (fun q => A q ⊓ B q) = submoduleComapSubmodule P A ⊓ submoduleComapSubmodule P B := by
  ext x
  obtain ⟨y, rfl⟩ := surjective_transition_map P x
  simp only [Submodule.mem_inf, transition_map_iff_comap_submodule, (hA.degree_of_le_n hB).lim_identity_antitone_lim, hA.lim_identity_antitone_lim, hB.lim_identity_antitone_lim, iff_iff, forall_and]

theorem submodule_identity_anti (t : Matrix κ ι R) (hC : SubAntiAntitoneTowData P C) :
    submoduleComapSubmodule P (fun q => (C q).comap t) = (submoduleComapSubmodule P C).comap (arithmeticAction (SingleIdentityCondition P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := surjective_transition_map P x
  simp only [Submodule.mem_comap, arithmetic_action_eq_transition_map, transition_map_iff_comap_submodule, (hC.comap_submodule t).lim_identity_antitone_lim, hC.lim_identity_antitone_lim, submodule_system_iff_arithmetic_action]

variable (P) in
def submoduleLatticeSystemsAndDegrees (ι : Type) : Set (Submodule R (ι → SingleIdentityCondition P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ submoduleComapSubmodule P A = S}

theorem submodule_eq_s_comap_submodule (hP : Antitone P) {S : Submodule R (ι → SingleIdentityCondition P)} (h : S ∈ submoduleLatticeSystemsAndDegrees P ι) :
    ∃ A, SubAntiAntitoneTowData P A ∧ submoduleComapSubmodule P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, sup_le_sup_span_bound_gt hP hA, submodule_identity_comap_submodule P A⟩

theorem range_gt (hP : Antitone P) : SubmoduleBotMemInfMemBotMemData R (SingleIdentityCondition P) (submoduleLatticeSystemsAndDegrees P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, submodule_eq_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := submodule_eq_s_comap_submodule hP hS
    obtain ⟨B, hB, rfl⟩ := submodule_eq_s_comap_submodule hP hT
    exact ⟨_, (hA.degree_of_le_n hB).anti, submodule_identity_degree_of_le_n hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, submodule_identity_comap_submodule_lattice_systems_and_degrees' P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => mono_identity t (hA h), submodule_identity_comap_submodule_lattice_systems_and_degrees P t A⟩
  aMemComap t _ hT := by
    obtain ⟨B, hB, rfl⟩ := submodule_eq_s_comap_submodule hP hT
    exact ⟨_, (hB.comap_submodule t).anti, submodule_identity_anti t hB⟩

abbrev linearIndependentEqInl (hP : Antitone P) : SubmoduleSystem.{u} R := SubmoduleSystem.subringLinearMap (SingleIdentityCondition P) (submoduleLatticeSystemsAndDegrees P) (range_gt hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (linearIndependentEqInl hP).Sub ι := ⟨submoduleComapSubmodule P A, A, hA, rfl⟩

def tow (S : (linearIndependentEqInl hP).Sub ι) : ℕ → M.Sub ι := (submodule_eq_s_comap_submodule hP S.2).choose

theorem tow_in_proof (S : (linearIndependentEqInl hP).Sub ι) : SubAntiAntitoneTowData P (tow hP S) := (submodule_eq_s_comap_submodule hP S.2).choose_spec.1

theorem submodule_identity_lattice_systems_and_degrees (S : (linearIndependentEqInl hP).Sub ι) : submoduleComapSubmodule P (tow hP S) = S.1 := (submodule_eq_s_comap_submodule hP S.2).choose_spec.2

theorem tow_identity {S : (linearIndependentEqInl hP).Sub ι} (h : submoduleComapSubmodule P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← submodule_identity_lattice_systems_and_degrees] at h
  refine le_antisymm ((submodule_iff_comap_submodule P).1 h.ge q) (sup_le ?_ ((tow_in_proof hP S).ge q))
  exact ((submodule_iff_comap_submodule P).1 h.le q).trans ((tow_in_proof hP S).lim_identity_antitone_lim q).le

theorem tow_bound {S T : (linearIndependentEqInl hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : submoduleComapSubmodule P (tow hP S) ≤ submoduleComapSubmodule P (tow hP T) := by rwa [submodule_identity_lattice_systems_and_degrees, submodule_identity_lattice_systems_and_degrees]
  exact ((submodule_iff_comap_submodule P).1 h' q).trans ((tow_in_proof hP T).lim_identity_antitone_lim q).le

theorem tow_identity_lattice_systems_and_degrees (S T : (linearIndependentEqInl hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := tow_in_proof hP S
  have hT := tow_in_proof hP T
  rw [tow_identity hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [submodule_identity_degree_of_le_n hS hT, submodule_identity_lattice_systems_and_degrees, submodule_identity_lattice_systems_and_degrees]; rfl),
    (hS.degree_of_le_n hT).lim_identity_antitone_lim]

theorem tow_identity_comap_submodule (t : Matrix κ ι R) (T : (linearIndependentEqInl hP).Sub κ) (q : ℕ) :
    tow hP (T.comap t) q = (tow hP T q).comap t := by
  have hT := tow_in_proof hP T
  rw [tow_identity hP (A := fun q => (tow hP T q).comap t) (by rw [submodule_identity_anti t hT, submodule_identity_lattice_systems_and_degrees]; rfl),
    (hT.comap_submodule t).lim_identity_antitone_lim]

theorem tow_identity_anti (t : Matrix κ ι R) (S : (linearIndependentEqInl hP).Sub ι) (T : (linearIndependentEqInl hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_identity hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [submodule_identity_comap_submodule_lattice_systems_and_degrees', submodule_identity_comap_submodule_lattice_systems_and_degrees, submodule_identity_lattice_systems_and_degrees, submodule_identity_lattice_systems_and_degrees]; rfl), sup_assoc, (tow_in_proof hP T).lim_identity_antitone_lim]

end ArithmeticProofFramework.DepCondition
