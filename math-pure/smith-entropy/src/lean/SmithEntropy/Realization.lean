module

public import SmithEntropy.Synthesis
public import SmithEntropy.Cap

@[expose] public section
noncomputable section

/-! Exactly the valid profiles arise. Realize each on one pair of integral projection lattices. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}
variable {I J G : Type} [AddCommGroup G] [Finite G]
variable [Fintype I] [Fintype J]

theorem from_quotient (f : (I → ℤ) →+ G) (hf : Surjective f) (b : Nat.card G ≤ B) :
    Valid B (Fintype.card I) (layer G) ∧ order B (layer G) = Nat.card G := by
  obtain ⟨d,hd,⟨e⟩⟩ := presentation f hf
  let : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  rw [Nat.card_congr e.toEquiv, size_of_group] at b ⊢
  rw [invariant e,read_levels]
  exact ⟨within d b,attained d b⟩

def reduce {T : Type} (d : Fin r → ℕ) (f : Fin r ↪ T) : (T → ℤ) →+ GroupOf d where
  toFun x i := ↑(x (f i))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem onto_reduce {T : Type} (d : Fin r → ℕ) (f : Fin r ↪ T) :
    Surjective (reduce d f) := by
  intro y
  choose a ha using fun i => ZMod.intCast_surjective (y i)
  refine ⟨extend f a (fun _ => 0),?_⟩
  funext i
  change ((extend f a (fun _ => 0) (f i) : ℤ) : ZMod (d i)) = _
  rw [f.injective.extend_apply,ha]

def glue (I J : Type) [Fintype I] [Fintype J] (d : Fin r → ℕ)
    (h : r ≤ min (Fintype.card I) (Fintype.card J)) : Gluing I J (GroupOf d) :=
  let f : Fin r ↪ I := Classical.choice (Embedding.nonempty_of_card_le (by
      simpa using le_trans h (min_le_left _ _)))
  let g : Fin r ↪ J := Classical.choice (Embedding.nonempty_of_card_le (by
      simpa using le_trans h (min_le_right _ _)))
  ⟨reduce d f, reduce d g, onto_reduce d f, onto_reduce d g⟩

def width (I J : Type) [Fintype I] [Fintype J] := min (Fintype.card I) (Fintype.card J)
def limit (I J : Type) [Fintype I] [Fintype J] := cap (Fintype.card I) (Fintype.card J)

variable [Nonempty I] [Nonempty J]

theorem actual (g : Gluing I J G) (h : g.Passes) :
    Valid (limit I J) (width I J) (layer G) ∧ order (limit I J) (layer G) = Nat.card G := by
  have b : Nat.card G ≤ limit I J := g.integer_criterion.mp h
  have p := from_quotient g.left g.ontoL b
  have q := from_quotient g.right g.ontoR b
  exact ⟨⟨fun t => le_min (p.1.width t) (q.1.width t),p.1.down,p.1.budget⟩,p.2⟩

def Realizable (I J : Type) [Fintype I] [Fintype J] (x : Profile) :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (g : Gluing I J G), g.Passes ∧ layer G = x

theorem attainable (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (x : Profile) :
    Realizable I J x ↔ Valid (limit I J) (width I J) x := by
  constructor
  · rintro ⟨G,_,_,g,h,rfl⟩
    exact (actual g h).1
  · intro h
    let d := factors (limit I J) (width I J) x
    let g := glue I J d le_rfl
    obtain ⟨eq,card⟩ := recover_group h
    refine ⟨GroupOf d,inferInstance,inferInstance,g,g.integer_criterion.mpr ?_,eq⟩
    exact card.le.trans (h.budget _)
end SmithEntropy.Layers
