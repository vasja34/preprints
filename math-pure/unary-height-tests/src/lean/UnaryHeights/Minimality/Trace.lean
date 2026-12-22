module

public import UnaryHeights.Minimality.Fixed

@[expose] public section

noncomputable section
namespace MinimalSystems.Products
open RankComparison.Cycle Function
open scoped Classical
variable {X Y : Type} (f : X → X) (x : X) (g : Y → Y) (y : Y)
variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L]
    [CharP L p] [IsAlgClosed L]

theorem dimensions (d : 0 < period f x) (e : 0 < period g y) :
    Module.finrank (ZMod p) (P f x g y p L) = period f x * period g y := by
  obtain ⟨m,_,a⟩ := finite_etale f x p L d
  obtain ⟨n,_,b⟩ := finite_etale g y p L e
  rw [← (tensorEquiv f x g y p L d).toLinearEquiv.finrank_eq,Module.finrank_tensorProduct,a,b]

theorem trace_formula (d : 0 < period f x) [Fintype (Orbit f x)] (u : R f x p L) :
    (∑ a, eval f x p L a u) = algebraMap (ZMod p) L
      (Algebra.trace (ZMod p) (FieldAt f x p) ((model f x p L d).symm u)) := by
  rw [trace_eq_sum_embeddings]
  refine Fintype.sum_equiv (chart f x p L d) _ _ fun a => ?_
  change eval f x p L a u = eval f x p L a
    (model f x p L d ((model f x p L d).symm u))
  rw [AlgEquiv.apply_symm_apply]

def collapse : Arrow f x (id : Unit → Unit) () :=
  ⟨fun _ => atDay _ _ 0,fun _ => rfl⟩

theorem transfer_trace (d : 0 < period f x) [Fintype (Orbit f x)] (u : R f x p L) :
    eval id () p L (atDay id () 0) (push p L (collapse f x) d
      (by simp [period]) u) = algebraMap (ZMod p) L
      (Algebra.trace (ZMod p) (FieldAt f x p) ((model f x p L d).symm u)) := by
  rw [push_value,← trace_formula]
  simp only [sumOver,collapse,↓reduceIte]

omit [IsAlgClosed L] in
theorem trace_unit (d : 0 < period f x) [Fintype (Orbit f x)] :
    (∑ a, eval f x p L a 1) = (period f x : L) := by
  have c := Fintype.card_congr (index f x d)
  rw [Fintype.card_fin] at c
  simp [← c]

end MinimalSystems.Products
