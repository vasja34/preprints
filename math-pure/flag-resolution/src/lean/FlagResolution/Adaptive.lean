module

public import FlagResolution.Sparse
public import Mathlib.Probability.ProductMeasure

/-! # An exact law on sparse sets with one measurable sample per radius -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Set MeasureTheory Scores

abbrev Stream := (j : ℕ) → Space (resolution j)
def product := Measure.infinitePi (fun j => law (resolution j))
instance product_prob : IsProbabilityMeasure product := by unfold product; infer_instance

def adaptiveValue (S : Set ℝ) (i : Query) (w : ℝ × Stream) :=
  value w.1 i (w.2 (select S w.1))

theorem patch {α : Type} [MeasurableSpace α] (f : ℕ → α → ℝ)
    (m : ∀ j, Measurable (f j)) {s : α → ℕ} (a : Measurable s) :
    Measurable (fun x => f (s x) x) := by
  have l : Measurable (fun p : α × ℕ => f p.2 p.1) :=
    measurable_from_prod_countable_left m
  exact l.comp (measurable_id.prodMk a)

theorem measurable_value (S : Set ℝ) (i : Query) : Measurable (adaptiveValue S i) := by
  refine patch (fun j (w : ℝ × Stream) => value w.1 i (w.2 j)) ?_
    ((measurable_select S).comp measurable_fst)
  intro j
  have f : Measurable (fun w : Stream => w j) := measurable_pi_apply j
  exact meas_value (m := resolution j) (X := ℝ × Stream) (U := fun w => w.2 j)
    measurable_fst (f.comp measurable_snd) i

theorem integral_select (S : Set ℝ) (i : Query) :
    (∫ w, adaptiveValue S i w ∂radial.prod product) =
    ∫ r, response (resolution (select S r)) r i ∂radial := by
  have a : Integrable (adaptiveValue S i) (radial.prod product) :=
    unit_int (measurable_value S i).aemeasurable
      (fun w => value_unit (resolution_pos _) w.1 i (w.2 _))
  rw [integral_prod _ a]
  apply integral_congr_ae
  filter_upwards with r
  let j := select S r
  have h : MeasurePreserving (fun w : Stream => w j) product (law (resolution j)) :=
    measurePreserving_eval_infinitePi (fun k => law (resolution k)) j
  change (∫ w : Stream, value r i (w j) ∂product) = ∫ u, value r i u ∂law (resolution j)
  have e := integral_map (μ := product) h.measurable.aemeasurable
    (f := value r i) ((meas_value measurable_const measurable_id i).aestronglyMeasurable)
  rw [h.map_eq] at e
  exact e.symm

def adaptive (K : Type) [Field K] (S : Set ℝ) : Law where
  Ω := ℝ × Stream
  μ := radial.prod product
  run w := Poly.draw K (Nat.mul_pos (by decide : 0 < 2) (resolution_pos (select S w.1)))
    (train w.1 (w.2 (select S w.1)))
  size := by
    simp_rw [Poly.draw_dim]
    exact (measurable_of_countable (f := fun j => 2*resolution j)).comp
      ((measurable_select S).comp measurable_fst)
  records i := by
    simp_rw [Poly.read]
    exact unit_int (measurable_value S i).aemeasurable
      (fun w => value_unit (resolution_pos _) w.1 i (w.2 _))

theorem resolved (K : Type) [Field K] {S : Set ℝ}
    (e : ∀ᵐ r ∂radial, r ∉ totals (localSet S r)) :
    (adaptive K S).matchesOn (flat Q) S := by
  intro i hi
  simp only [Law.mean,adaptive,Poly.read]
  rw [← integral_table]
  exact (integral_select S i).trans (integral_congr_ae ((radial_ae.and e).mono fun _ h =>
    safe_response h.1 (select_safe (clearance h.2)) hi))

theorem countable_closure (K : Type) [Field K] {S : Set ℝ} (c : (closure S).Countable) :
    (adaptive K S).matchesOn (flat Q) S :=
  resolved K (sparse c)

theorem union (K : Type) [Field K] {h t : ℝ} (hp : 0 < h) (tp : 0 < t) :
    (adaptive K (grid h ∪ grid t)).matchesOn (flat Q) (grid h ∪ grid t) := by
  apply countable_closure
  rw [closure_union]
  exact (lattice_sparse hp).union (lattice_sparse tp)

end FlagResolution.Phase
