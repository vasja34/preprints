module

public import SmithEntropy.Primary
public import SmithEntropy.Realization
public import SmithEntropy.Adaptive

@[expose] public section
noncomputable section

/-! Recover the group up to additive isomorphism and transport the query lower bounds to actual complementary lattices. -/

namespace SmithEntropy.Layers

open Function

theorem rearrange {I J : Type} (d : J → ℕ) (e : I ≃ J) :
    Nonempty (GroupOf d ≃+ GroupOf (d ∘ e)) := by
  let a : GroupOf d ≃ GroupOf (d ∘ e) := (Equiv.piCongrLeft' (fun i => ZMod (d i)) e.symm)
  exact ⟨{ a with map_add' := fun _ _ => rfl }⟩

theorem classified {G H : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H] :
    layer G = layer H ↔ Nonempty (G ≃+ H) := by
  classical
  refine ⟨fun h => ?_,fun ⟨e⟩ => invariant e⟩
  obtain ⟨I,_,a,⟨e⟩⟩ := primaries G
  obtain ⟨J,_,b,⟨f⟩⟩ := primaries H
  rw [invariant e,invariant f] at h
  have sizes (q : Query) : Fintype.card {i // a i = q} = Fintype.card {j // b j = q} := by
    rcases q with ⟨p,k⟩
    have z := exact_factors a p k
    rw [h] at z
    exact Nat.add_right_cancel (z.symm.trans (exact_factors b p k))
  let t (q : Query) := Fintype.equivOfCardEq (sizes q)
  let u : I ≃ J := Equiv.ofFiberEquiv t
  have eq : (orderAt ∘ b) ∘ u = orderAt ∘ a := by
    funext i; exact congrArg orderAt (Equiv.ofFiberEquiv_map t i)
  have ex := rearrange (orderAt ∘ b) u
  rw [eq] at ex
  obtain ⟨g⟩ := ex
  exact ⟨e.trans (f.trans g).symm⟩

theorem smith {I J G : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    [AddCommGroup G] [Finite G] (g : Gluing I J G) (h : g.Passes) :
    Nonempty (G ≃+ GroupOf (factors (limit I J) (width I J) (layer G))) :=
  classified.mp (recover_group (actual g h).1).1.symm

variable (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem adaptive :
    IsLeast {n | ∃ t : Tree n, ∀ x, Realizable I J x → t.run x = x}
      (Nat.primeCounting (limit I J)) := by
  simp_rw [attainable]
  exact adaptive_optimum _ (lt_min Fintype.card_pos Fintype.card_pos)

theorem fixed :
    IsLeast {n | ∃ s : List Query, s.length ≤ n ∧ ∀ x y, Realizable I J x →
      Realizable I J y → (∀ q ∈ s.toFinset, x q = y q) → x = y} (grid (limit I J)).card := by
  simp_rw [attainable]
  exact fixed_optimum _ (lt_min Fintype.card_pos Fintype.card_pos)
end SmithEntropy.Layers
