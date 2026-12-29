module

public import CommonBounds.Lift
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The least separately concave majorant of one copula is a copula -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Filter Topology

def fullCycle (F : Sheet) := transposeSheet (liftRows (transposeSheet (liftRows F)))

def cycleSequence (F : Sheet) : ℕ → Sheet
  | 0 => F
  | n+1 => fullCycle (cycleSequence F n)

def alternatingLimit (F : Sheet) : Sheet := fun x y => ⨆ n, cycleSequence F n x y

variable {F G : Sheet} {x y z : ℝ}

theorem Copula.stages (c : Copula F) (n : ℕ) : Copula (cycleSequence F n) := by
  induction n with
  | zero => exact c
  | succ _ h => exact h.lift.flip.lift.flip

theorem Copula.sandwich (c : Copula F) (n : ℕ) (hx : UnitPt x) (hy : UnitPt y) :
    cycleSequence F n x y ≤ liftRows (cycleSequence F n) x y ∧
    liftRows (cycleSequence F n) x y ≤ cycleSequence F (n+1) x y :=
  ⟨(c.stages n).to_lift hx hy,(c.stages n).lift.flip.to_lift hy hx⟩

theorem Copula.converges (c : Copula F) (hx : UnitPt x) (hy : UnitPt y) :
    Tendsto (fun n => cycleSequence F n x y) atTop (𝓝 (alternatingLimit F x y)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ fun n =>
      (c.sandwich n hx hy).1.trans (c.sandwich n hx hy).2
  refine ⟨x,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (c.stages n).le_x hx hy

theorem Copula.full_limit (c : Copula F) (hx : UnitPt x) (hy : UnitPt y) :
    Tendsto (fun n => cycleSequence F (n+1) x y) atTop (𝓝 (alternatingLimit F x y)) :=
  (c.converges hx hy).comp (tendsto_add_atTop_nat 1)

theorem Copula.half_limit (c : Copula F) (hx : UnitPt x) (hy : UnitPt y) :
    Tendsto (fun n => liftRows (cycleSequence F n) x y) atTop (𝓝 (alternatingLimit F x y)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (c.converges hx hy) (c.full_limit hx hy)
    (fun n => (c.sandwich n hx hy).1) (fun n => (c.sandwich n hx hy).2)

theorem Copula.fixed_value (c : Copula F) (hx : UnitPt x) (hy : UnitPt y)
    (v : ℝ) (h : ∀ n, cycleSequence F n x y = v) : alternatingLimit F x y = v :=
  tendsto_nhds_unique (c.converges hx hy)
    (tendsto_const_nhds.congr (fun n => (h n).symm))

theorem Copula.hull_copula (c : Copula F) : Copula (alternatingLimit F) where
  zeroLeft := fun _ h => c.fixed_value zero_pt h 0 (fun n => (c.stages n).zeroLeft h)
  zeroRight := fun _ h => c.fixed_value h zero_pt 0 (fun n => (c.stages n).zeroRight h)
  oneLeft := fun u h => c.fixed_value one_pt h u (fun n => (c.stages n).oneLeft h)
  oneRight := fun u h => c.fixed_value h one_pt u (fun n => (c.stages n).oneRight h)
  rect := by
    intro a b u v a0 ab b1 u0 uv v1
    have ha : UnitPt a := ⟨a0,ab.trans b1⟩
    have hb : UnitPt b := ⟨a0.trans ab,b1⟩
    have hu : UnitPt u := ⟨u0,uv.trans v1⟩
    have hv : UnitPt v := ⟨u0.trans uv,v1⟩
    exact le_of_tendsto_of_tendsto ((c.converges ha hv).add (c.converges hb hu))
      ((c.converges ha hu).add (c.converges hb hv))
      (Eventually.of_forall fun n => (c.stages n).rect a0 ab b1 u0 uv v1)

theorem chord_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ ⦃t⦄, UnitPt t → Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (q : ∀ n, Bends 0 1 (f n)) : Bends 0 1 g := by
  intro a b d a0 ab bd d1
  have ha := h ⟨a0,(ab.trans bd).trans d1⟩
  have hb := h ⟨a0.trans ab,bd.trans d1⟩
  have hd := h ⟨(a0.trans ab).trans bd,d1⟩
  exact le_of_tendsto_of_tendsto ((ha.const_mul (d-b)).add (hd.const_mul (b-a)))
    (hb.const_mul (d-a)) (Eventually.of_forall fun n => q n a0 ab bd d1)

theorem Copula.hull_shaped (c : Copula F) : Shaped (alternatingLimit F) where
  toCopula := c.hull_copula
  bend := by
    constructor
    · intro t l r
      exact chord_limit (f := fun n u => liftRows (cycleSequence F n) u t)
        (fun _ hx => c.half_limit hx ⟨l,r⟩) (fun n => (c.stages n).lift_bend ⟨l,r⟩)
    intro t l r
    exact chord_limit (f := fun n => cycleSequence F (n+1) t)
      (fun _ hx => c.full_limit ⟨l,r⟩ hx) (fun n => (c.stages n).lift.flip.lift_bend ⟨l,r⟩)

theorem Copula.to_hull (c : Copula F) : Under F (alternatingLimit F) := by
  intro x y hx hy
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (c.converges hx hy)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n h => exact h.trans ((c.sandwich n hx hy).1.trans (c.sandwich n hx hy).2)

theorem Copula.hull_under (c : Copula F) (h : Under F G) (b : Separate 0 1 G) :
    Under (alternatingLimit F) G := by
  have t : ∀ n, Under (cycleSequence F n) G := by
    intro n
    induction n with
    | zero => exact h
    | succ n i =>
      have j := (c.stages n).lift_under i (fun _ e => b.1 e.1 e.2)
      exact ((c.stages n).lift.flip.lift_under j.flip (fun _ e => b.2 e.1 e.2)).flip
  intro x y hx hy
  exact le_of_tendsto (c.converges hx hy) (Eventually.of_forall fun n => t n hx hy)

end CommonBounds
