module

public import SmithEntropy.ProbeTotal
public import SmithEntropy.Certificate

@[expose] public section
noncomputable section

/-! Complete-test totals classify the order. The first indices at prime powers classify the finite group. -/

namespace SmithEntropy.Probe

open Layers SmithEntropy.Flag Gluing
variable {I J G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
variable [Fintype I] [Fintype J] (g : Gluing I J G) (h : Gluing I J H)

def SameTotals : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R] {n : ℕ} (u w : R → Prop) (v : Matrix R (Fin n) ℤ),
    Full u w v → g.totalIndex u w v = h.totalIndex u w v

theorem totals_iff : SameTotals g h ↔ Nat.card G = Nat.card H := by
  constructor
  · intro e
    rw [← Diagonal.order g,←Diagonal.order h]
    exact e _ _ _ Diagonal.full
  · intro e R _ _ n u w v t
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card G ^ zeros u w from pow_pos Nat.card_pos _)
    rw [g.count_formula u w v t,e,h.count_formula u w v t]

omit [Fintype I] [Fintype J] in
theorem first_iff :
    (∀ (p : Prime) (j : ℕ), g.jump left right (columns (p.val^j)) 0 =
      h.jump left right (columns (p.val^j)) 0) ↔ Nonempty (G ≃+ H) := by
  constructor
  · intro e
    apply classified.mp
    funext q
    rcases q with ⟨p,k⟩
    rw [← observable g,←observable h,reading,reading,e p (k+1),e p k]
    rfl
  · rintro ⟨a⟩ p j
    rw [first_index,first_index,intrinsic a]

end SmithEntropy.Probe
