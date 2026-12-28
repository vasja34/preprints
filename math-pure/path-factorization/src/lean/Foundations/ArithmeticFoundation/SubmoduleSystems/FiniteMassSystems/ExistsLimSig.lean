-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem monotone_l_le (f : M.subalgebraEnd) {A B : M.Sub ι} (h : A ≤ B) : A.subRealValuedLattice f ≤ B.subRealValuedLattice f :=
  (galois_connection_sub f).monotone_l h

theorem neg_mem_le_antisymm_eq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subRealValuedLattice (-f) = A.subRealValuedLattice f := by
  have le : ∀ g : M.subalgebraEnd, A.subRealValuedLattice (-g) ≤ A.subRealValuedLattice g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.subRealValuedLattice g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem sub_bound_exists_lim_sig (f g : M.subalgebraEnd) : (⊤ : M.Sub ι).subRealValuedLattice (f * g) ≤ (⊤ : M.Sub ι).subRealValuedLattice f := by
  rw [mul_identity_kill_scalar]
  exact monotone_l_le f le_top

theorem sub_iff_exists_lim_sig {f : M.subalgebraEnd} : (⊤ : M.Sub Unit).subRealValuedLattice f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ bot_identity ⊤⟩
  exact congrFun (sub_iff_s_identity.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem sub_identity_exists_lim_sig (f : M.subalgebraEnd) : (⊤ : M.Sub ι).subRealValuedLattice f = ((⊤ : M.Sub Unit).subRealValuedLattice f).pow ι := by
  rw [← sub_matrix_eq_kill_scalar, sub_eq_top_left]

theorem linear_map_congr_fun_eq_exists_lim_sig {e : M.subalgebraEnd} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).subRealValuedLattice e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem value_eq_zero_exists_lim_sig {e e' : M.subalgebraEnd} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).subRealValuedLattice e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem sub_identity_subalgebra_end {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).subRealValuedLattice (e + e') = (⊤ : M.Sub ι).subRealValuedLattice e ⊔ (⊤ : M.Sub ι).subRealValuedLattice e' ∧
      (⊤ : M.Sub ι).subRealValuedLattice e ⊓ (⊤ : M.Sub ι).subRealValuedLattice e' = ⊥ := by
  refine ⟨le_antisymm (add_bound_kill_scalar e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => sub_iff_s_identity.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using sub_bound_exists_lim_sig (ι := ι) (e + e') e
  · simpa only [add_mul, heImpl, h, zero_add] using sub_bound_exists_lim_sig (ι := ι) (e + e') e'
  · exact (linear_map_congr_fun_eq_exists_lim_sig he hx.1 i).symm.trans (value_eq_zero_exists_lim_sig h hx.2 i)

theorem submodule_system_eq_bot {f : M.subalgebraEnd} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ subKillScalar f ⊥ = ⊥ :=
  bot_unique fun _ hx => sub_iff_s_identity.2 <| funext fun i =>
    hf ((congrFun (sub_iff_s_identity.1 (iff_iff_sub_kill_scalar.1 hx.2)) i).trans (map_zero f.1).symm)

theorem inr_iff_exists_lim_sig (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.subalgebraEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have statement_eq_proof_type : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact statement_eq_proof_type ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem from_cols_eq_comap_submodule (f : M.subalgebraEnd) : (evalDistinctEqComapSubmodule f).map (selImpl R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => sel_iff.2 ⟨Sum.elim y fun _ => f.1 (y ()), comap_submodule_iff_inr.2 rfl, rfl⟩

theorem sel_eq_sub (f g : M.subalgebraEnd) :
    (evalDistinctEqComapSubmodule f ⊓ evalDistinctEqComapSubmodule g).map (selImpl R Sum.inl) = (⊥ : M.Sub Unit).subKillScalar (f - g) := by
  refine Sub.ext fun y => sel_iff.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact sub_iff_s_identity.2 (funext fun _ => sub_eq_zero.2 ((comap_submodule_iff_inr.1 hx.1).symm.trans (comap_submodule_iff_inr.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨comap_submodule_iff_inr.2 rfl, comap_submodule_iff_inr.2
      (sub_eq_zero.1 (congrFun (sub_iff_s_identity.1 (iff_iff_sub_kill_scalar.1 hy)) ()))⟩, rfl⟩
end Elements

section absSubNonpos
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem add_bound_exists_lim_sig (A B : M.Sub ι) : rank (A ⊔ B) ≤ rank A + rank B := by
  linarith [rank_sup_add_rank_inf A B, subspace_rank_nonneg (A ⊓ B)]

theorem value_nonneg_exists_lim_sig (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : rank (M := M) (S.subRealValuedLattice f) ≤ rank S := by
  linarith [sub_identity_finite_mass_submodule_system_sub f S, subspace_rank_nonneg (M := M) (S ⊓ subKillScalar f ⊥)]

theorem add_zero_exists_lim_sig {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Injective f.1) (S : M.Sub ι) :
    rank (M := M) (S.subRealValuedLattice f) = rank S := by
  rw [sub_identity_finite_mass_submodule_system_sub f S, submodule_system_eq_bot hf, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem inr_iff_finite_mass_systems (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : rank (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = M.mass)
    (h₂ : rank Γ = M.mass) : ∃ f : M.toSubmoduleSystem.subalgebraEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have g_eq_inl : (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = ⊤ := CompleteRankLattice.a_eq_top (L := M.Sub Unit) h₁.ge
  have split := rank_eq_rank_map_add_rank_inf_ker (selImpl R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.comap (selImpl R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    CompleteRankLattice.a_eq_bot (L := M.Sub (Unit ⊕ Unit)) (by rw [sub_card_eq]; linarith)
  refine inr_iff_exists_lim_sig Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := sel_iff.1 (g_eq_inl.ge (x_mem_sub fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (sub_iff_s_identity.1 (ker.le ⟨hx, comap_submodule_iff_order_on_submodules.2 (sub_iff_s_identity.2 (funext fun _ => h))⟩)) _

theorem sel_identity_exists_lim_sig {f : M.toSubmoduleSystem.subalgebraEnd} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ evalDistinctEqComapSubmodule f) :
    rank (G.map (selImpl R Sum.inl) : M.Sub Unit) = rank G := by
  have ker : G ⊓ Sub.comap (selImpl R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (sub_iff_s_identity.1 (comap_submodule_iff_order_on_submodules.1 hx.2)) ()
    refine sub_iff_s_identity.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [comap_submodule_iff_inr.1 (h hx.1), fst, map_zero]; rfl)
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem sel_identity_le_rfl (f : M.toSubmoduleSystem.subalgebraEnd) : rank (M := M) (evalDistinctEqComapSubmodule f) = M.mass := by
  rw [← sel_identity_exists_lim_sig le_rfl, from_cols_eq_comap_submodule, FiniteMassSubmoduleSystem.mass]

theorem sub_meet (f g : M.toSubmoduleSystem.subalgebraEnd) : RealValuedLattice.rankDistance (L := M.Sub (Unit ⊕ Unit)) (evalDistinctEqComapSubmodule f) (evalDistinctEqComapSubmodule g) =
    2 * rank ((⊤ : M.Sub Unit).subRealValuedLattice (f - g) : M.Sub Unit) := by
  have meet := sel_identity_exists_lim_sig (M := M) (inf_le_left : evalDistinctEqComapSubmodule f ⊓ evalDistinctEqComapSubmodule g ≤ evalDistinctEqComapSubmodule f)
  have c_ne_pow := rank_sup_add_rank_inf (M := M) (evalDistinctEqComapSubmodule f) (evalDistinctEqComapSubmodule g)
  have rank := sub_identity_finite_mass_submodule_system_sub (f - g) (⊤ : M.Sub Unit)
  rw [sel_eq_sub] at meet
  rw [sel_identity_le_rfl, sel_identity_le_rfl, FiniteMassSubmoduleSystem.mass] at c_ne_pow
  rw [top_inf_eq] at rank
  rw [RealValuedLattice.rankDistance, sub_card_eq, sub_card_eq]
  linarith

theorem rel_le_card (f g : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : RealValuedLattice.rel (S.subRealValuedLattice f : M.Sub ι) (S.subRealValuedLattice g) ≤
    Fintype.card ι * rank ((⊤ : M.Sub Unit).subRealValuedLattice (f - g) : M.Sub Unit) := by
  have le : S.subRealValuedLattice f ≤ S.subRealValuedLattice g ⊔ (⊤ : M.Sub ι).subRealValuedLattice (f - g) := by
    have := add_bound_kill_scalar g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (monotone_l_le _ le_top) _)
  have := (pow_le_pow_left_succ_le_succ_le (M := M) (sup_le le le_sup_left)).trans (add_bound_exists_lim_sig _ _)
  rw [sub_identity_exists_lim_sig, sub_eq_card_finite_mass_submodule_system_sub] at this
  rw [RealValuedLattice.rel_eq_sub_directed_partial_sups, sub_card_eq, sub_card_eq]
  linarith

theorem exists_lim_sig (f : ℕ → M.toSubmoduleSystem.subalgebraEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (Sub.subRealValuedLattice (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleSystem.subalgebraEnd, Tendsto (fun n => rank (Sub.subRealValuedLattice (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := RealValuedLattice.exists_lim_sig (L := M.Sub (Unit ⊕ Unit)) (fun n => evalDistinctEqComapSubmodule (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [sub_meet (f m) (f n), hN m hm n hn]
  have length : rank Γ = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [sub_card_eq, sel_identity_le_rfl] using RealValuedLattice.sub_bound (L := M.Sub _) (evalDistinctEqComapSubmodule (f n)) Γ
  have g_eq_inl : rank (Γ.map (selImpl R Sum.inl) : M.Sub Unit) = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (rank_distance_image_le (selImpl R Sum.inl) _ Γ))).symm
    rw [from_cols_eq_comap_submodule]
    exact RealValuedLattice.sub_bound (L := M.Sub Unit) ⊤ (Γ.map (selImpl R Sum.inl))
  obtain ⟨g, hg⟩ := inr_iff_finite_mass_systems Γ g_eq_inl length
  obtain rfl : Γ = evalDistinctEqComapSubmodule g := Sub.ext fun x => (hg x).trans comap_submodule_iff_inr.symm
  simp only [sub_meet] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end absSubNonpos

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
