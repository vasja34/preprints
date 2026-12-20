-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
public import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem

variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : MeasurableSpaceMeasureFinCellData Ω (M.Sub Unit))

theorem subalgebra_end_eq_sub : ∃ e : Set Ω → M.toSubmoduleSystem.subalgebraEnd, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.subRealValuedLattice (e E) ⊤ = C.cell E ∧ Sub.subRealValuedLattice (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => mul_eq_sub (C.is_compl_cell hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem f_eq_g_sub_le_s {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toSubmoduleSystem.subalgebraEnd}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ subKillScalar (f - g) ⊥ :=
    fun G hG s t x hx => iff_iff_sub_kill_scalar.2 (sub_iff_s_identity.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have mulMemOfReal : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ subKillScalar (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.hCellIdentityComapSubmodule _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← sub_iff_exists_lim_sig, ← le_bot_iff, galois_connection_sub, ← (C.is_compl_cell hE).sup_eq_top]
  exact sup_le (mulMemOfReal E hE (.inl subset_rfl)) (mulMemOfReal _ hE.compl (.inr subset_rfl))

section cellSubLeS
variable {C} {e : Set Ω → M.toSubmoduleSystem.subalgebraEnd} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.subRealValuedLattice (e E) ⊤ = C.cell E ∧ Sub.subRealValuedLattice (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem cell_bound_eventually_le_eq (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  linear_map_congr_fun_eq_exists_lim_sig (he E hE).1 ((he E hE).2.1.ge (C.cell_bound hG hE (.of_forall fun _ hu => h hu) hx)) ()

theorem value_eq_zero_sub_le_s (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  value_eq_zero_exists_lim_sig (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.cell_bound hG hE.compl (.of_forall fun _ hu => h hu) hx)) ()

theorem univ_eq_one_sub_le_s : e Set.univ = 1 :=
  f_eq_g_sub_le_s C .univ .univ fun G hG _ _ _ hx => cell_bound_eventually_le_eq he .univ hG hx G.subset_univ

theorem inter_eq_mul (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine f_eq_g_sub_le_s C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [cell_bound_eventually_le_eq he hF hG hx t]
    obtain s | s := s
    · rw [cell_bound_eventually_le_eq he hE hG hx s, cell_bound_eventually_le_eq he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [value_eq_zero_sub_le_s he hE hG hx s,
        value_eq_zero_sub_le_s he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [value_eq_zero_sub_le_s he hF hG hx t, map_zero,
      value_eq_zero_sub_le_s he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem union_eq_add_sub_le_s (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine f_eq_g_sub_le_s C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [cell_bound_eventually_le_eq he hE hG hx s, value_eq_zero_sub_le_s he hF hG hx (s.trans h.subset_compl_right), add_zero,
      cell_bound_eventually_le_eq he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [value_eq_zero_sub_le_s he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [cell_bound_eventually_le_eq he hF hG hx t, cell_bound_eventually_le_eq he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [value_eq_zero_sub_le_s he hF hG hx t, value_eq_zero_sub_le_s he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem sub_le_s_quotient_and_graded_systems (S : M.Sub Unit) : C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → Sub.subRealValuedLattice (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [sub_iff_kill_scalar (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end cellSubLeS

end ArithmeticProofFramework.ComplSubsetComplComplUnionTheory
