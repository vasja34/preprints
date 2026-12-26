module

public import SmithLayers.Leading
public import SmithLayers.Nullity

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open SmithLayers.Integral SmithLayers.Measure SmithLayers.Tensor SmithLayers.Weighted Finset
variable {n r i j : ℕ} {S T : Mask}

set_option synthInstance.maxSize 256

theorem final_three (a : 3 ≤ n) : Pins.free (baseEntries n) = 0 := by
  have e := (content_pos (show 1 < n+1 by omega)).ne'
  have f := (eps_pos (show 1 < n by omega)).ne'
  rw [Pins.free,Pins.active_sum,Fin.sum_univ_three,Fintype.card_fin,baseEntries,
    ite_eq_right (show n ≠ 1 by omega),ite_eq_right (show n ≠ 2 by omega)]
  simp [e,f]

theorem positions (a : 1 ≤ n) :
    Nonempty (Kernel n ≃ₗ[ℤ] (Fin (Fintype.card (FreeTags n) + Pins.free (baseEntries n)) → ℤ)) := by
  obtain ⟨v⟩ := Pins.kernel_free (ambient_smith a).1
  have s : Fintype.card (Pins.ZeroPos (padded (Outside n) Empty (entries n))) =
      Fintype.card (Fin (Fintype.card (FreeTags n) + Pins.free (baseEntries n))) := by
    rw [Pins.free_count,Pins.pad_free,Fintype.card_empty,zero_add,entries,Pins.pad_free,Fintype.card_fin]
  exact ⟨(v.trans (AddEquiv.arrowCongr (Fintype.equivOfCardEq s)
    (AddEquiv.refl _))).toIntLinearEquiv⟩

theorem full_rank (a : 1 ≤ n) : Module.finrank ℤ (Kernel n) =
    Fintype.card (FreeTags n) + Pins.free (baseEntries n) := by
  obtain ⟨v⟩ := positions a
  rw [v.finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem small_weights :
    Module.finrank ℤ (Kernel 1) = 4 ∧ Fintype.card (FreeTags 1) = 2 ∧
    Module.finrank ℤ (Kernel 2) = 6 ∧ Fintype.card (FreeTags 2) = 5 := by
  rw [full_rank (n:=1) (by decide),full_rank (n:=2) (by decide),free_size,free_size,
    Pins.free,Pins.free,Pins.active_sum,Pins.active_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  decide

theorem catalan_rank (a : 3 ≤ n) : Module.finrank ℤ (Kernel n) = Nat.card (Perfect n) := by
  rw [full_rank (by omega),final_three a,add_zero,free_size,(catalan n).1]

theorem integral_relations (a : 3 ≤ n) :
    ∃ b : Module.Basis (FreeTags n) ℤ (Kernel n), ∀ u, b u = relation u := by
  have p := positions (n:=n) (by omega)
  rw [final_three a,add_zero] at p
  obtain ⟨v⟩ := p
  let e : (Fin (Fintype.card (FreeTags n)) → ℤ) ≃ₗ[ℤ] (FreeTags n → ℤ) :=
    (AddEquiv.arrowCongr (Fintype.equivFin (FreeTags n)).symm
    (AddEquiv.refl ℤ)).toIntLinearEquiv
  refine integral_basis (v.trans e) (fun u => height u.val) relation (read n)
    leading_square (fun i j neq le => ?_)
  exact (leading_coeff i j le).trans (ite_eq_right neq)

/-- Index the actual integral basis by all noncrossing perfect matchings. -/
theorem matching_basis (a : 3 ≤ n) :
    ∃ b : Module.Basis (Perfect n) ℤ (Kernel n), ∀ u, b (endpoints n u) = relation u := by
  obtain ⟨b,e⟩ := integral_relations a
  refine ⟨b.reindex (endpoints n),fun u => ?_⟩
  simp [e]

end SmithLayers.Matching
