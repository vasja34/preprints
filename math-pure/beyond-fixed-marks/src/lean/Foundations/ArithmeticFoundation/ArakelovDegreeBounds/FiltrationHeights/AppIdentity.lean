-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open RealValuedLattice SubmoduleSystem FiniteMassSubmoduleSystem
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L'] {P : L → L' → Prop}

theorem exists_dense_one_div_pos_of_nat (iso : ∀ {a a' b b'}, P a a' → P b b' → rankDistance a' b' = rankDistance a b)
    (dense : ∀ a, a ∈ rankClosure {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose b hb is_open_mem_target using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_lim_sig b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [rel_triangle (b m) a (b n), sup_comm_inf_comm_eq (b m) a, is_open_mem_target m, is_open_mem_target n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (rankDistance a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, rel_triangle c (b' n) x', sup_comm_inf_comm_eq c (b' n), rel_triangle (b n) a x, sup_comm_inf_comm_eq (b n) a, is_open_mem_target n]

theorem exists_lattice_hom (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ rankClosure {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → rankDistance a' b' = rankDistance a b := fun {a a' b b'} ha hb => by
    simp only [rankDistance]
    linarith [val_sup_add_val_inf a b, val_sup_add_val_inf a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using exists_dense_one_div_pos_of_nat iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_rel_add_rel_eq_zero (le_antisymm ((hf a a a' h).trans_eq (value_eq_zero_directed_partial_sups a)) (rank_distance_nonneg _ _))
  have eval_bound_in_proof : ∀ a b, rankDistance (f a) (f b) ≤ rankDistance a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, is_open_mem_target⟩ := dense b (ε / 2) (half_pos hε)
    linarith [rel_triangle (f a) x' (f b), sup_comm_inf_comm_eq x' (f b), hf a x x' hx, hf b x x' hx, rel_triangle a b x]
  have hvalImpl : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, is_open_mem_target⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (sub_bound (f a) x')
    have h₂ := abs_le.1 (sub_bound a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine le_antisymm_le_of_forall_pos_le_add_eq dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (eval_bound_in_proof _ _).trans (rel_identity_add_le_add_le_directed_partial_sups ..)) (fun _ _ => (rel_identity_add_le_add_le_directed_partial_sups ..).trans (eval_bound_in_proof _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine le_antisymm_le_of_forall_pos_le_add_eq dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (eval_bound_in_proof _ _).trans (rel_identity_add_le_add_le_directed_partial_sups ..)) (fun _ _ => (rel_identity_add_le_add_le_directed_partial_sups ..).trans (eval_bound_in_proof _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => a_eq_b_directed_partial_sups (mono.map_inf_le a b) ?_⟩, ext, hvalImpl⟩
  have h := val_sup_add_val_inf (f a) (f b)
  rw [← hsup, hvalImpl, hvalImpl, hvalImpl] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [hvalImpl (a ⊓ b), val_sup_add_val_inf a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : FiniteMassSubmoduleSystem.{u} R}

theorem comap_submodule_eq_sub_app_identity {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    rank (B.comap t : N.Sub ι) = rank (⊤ : N.Sub ι) + rank B - rank ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [rel_eq_sub le_sup_right, rel_eq_sub le_top] at e
  linarith

theorem app_identity_filtration_heights {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (rel_identity_comap_submodule : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → rank A' = rank A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ rankClosure {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    exists_lattice_hom (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) rel_identity_comap_submodule sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), rank (f ι A) = rank A := hlg
  have eval_bound_in_proof : ∀ ι [Fintype ι] (A B : N.Sub ι), rankDistance (f ι A) (f ι B) ≤ rankDistance A B := fun ι _ =>
    rank_distance_map_le (OrderHomClass.mono (f ι)) (hlg ι)
  have hmapImpl : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine le_antisymm_le_of_forall_pos_le_add_eq (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (eval_bound_in_proof κ (A.map t) (B.map t)).trans (rank_distance_image_le t A B)
    · exact (rank_distance_image_le t (f ι A) (f ι B)).trans (eval_bound_in_proof ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => CompleteRankLattice.a_eq_bot ((hlg ι ⊥).trans FiniteMassSubmoduleSystem.rank_bot).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.comap t) = (f κ B).comap t := fun {ι κ} _ _ t B => by
    refine eq_of_le_of_rank_ge (Sub.comap_submodule_iff.1 ?_) (le_of_eq ?_)
    · rw [← hmapImpl]
      exact OrderHomClass.mono (f κ) (Sub.comap_submodule_le_b t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← hmapImpl]
        exact SupHomClass.map_sup (f κ) _ B
      rw [comap_submodule_eq_sub_app_identity, ← e, ← htop, hlg, hlg, hlg, hlg, comap_submodule_eq_sub_app_identity]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, hmapImpl, hcomap⟩, hlg, ext⟩

end ArithmeticProofFramework.BasisTensorProductTheory
