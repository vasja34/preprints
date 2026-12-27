module

public import History.Pairing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! Two axes with the same weight form a plane over the field with
three elements. The reference on it is the line spanned by (1,1). -/
namespace History
noncomputable section
open Module
abbrev Scalar := ZMod 3
abbrev Fibre := Scalar × Scalar
abbrev Plane := Submodule Scalar Fibre

def linePart (b : Bool) : Submodule Scalar Scalar := if b then ⊤ else ⊥

def maskPlane (a b : Bool) : Plane := (linePart a).prod (linePart b)

def slant : Plane := LinearMap.range
  ((LinearMap.id : Scalar →ₗ[Scalar] Scalar).prod LinearMap.id)

theorem slant_rank : finrank Scalar slant = 1 := by
  let f := (LinearMap.id : Scalar →ₗ[Scalar] Scalar).prod LinearMap.id
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  rw [show slant = f.range from rfl, LinearMap.finrank_range_of_inj inj]
  simp

theorem slant_meet (a b : Bool) :
    slant ⊓ maskPlane a b = if a && b then slant else ⊥ := by
  by_cases h : a && b
  · have e := Bool.and_eq_true _ _ |>.mp h
    simp [e.1, e.2, maskPlane, linePart]
  · rw [ite_eq_right h]
    refine eq_bot_iff.mpr ?_
    intro x hx
    obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp (show x ∈ slant from hx.1)
    have pair := Submodule.mem_prod.mp hx.2
    change s ∈ linePart a ∧ s ∈ linePart b at pair
    have zero : s = 0 := by
      cases a <;> cases b <;> simp_all [linePart]
    simp [zero]

theorem mask_inter (a b c e : Bool) :
    maskPlane a b ⊓ maskPlane c e = maskPlane (a && c) (b && e) := by
  unfold maskPlane
  have inter (v w : Bool) : linePart v ⊓ linePart w = linePart (v && w) := by
    cases v <;> cases w <;> simp [linePart]
  rw [Submodule.prod_inf_prod, inter, inter]

def planeDim (s : Plane) : ℝ := finrank Scalar s

theorem mask_dim (a b : Bool) :
    planeDim (maskPlane a b) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
  have dim (b : Bool) : (finrank Scalar (linePart b) : ℝ) = if b then 1 else 0 := by
    cases b
    · exact (congrArg Nat.cast (finrank_bot Scalar Scalar)).trans (Nat.cast_zero (R := ℝ))
    · exact (congrArg Nat.cast ((finrank_top Scalar Scalar).trans (finrank_self Scalar))).trans
        (Nat.cast_one (R := ℝ))
  unfold planeDim maskPlane
  rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod, Nat.cast_add, dim, dim]

variable {α : Type} [Fintype α] {l : α → Label} {v : α → ℝ}
  (m : Matching v l) (total : ∑ i, v i = 1)

def weightedDim {V : Type} [AddCommGroup V] [Module Scalar V]
    (s : α × α → Submodule Scalar V) :=
  ∑ i, m.weight i * ((finrank Scalar (s i) : ℝ)/2)

theorem weight_modular {V : Type} [AddCommGroup V] [Module Scalar V]
    [FiniteDimensional Scalar V] (a b : α × α → Submodule Scalar V) :
    weightedDim m (a ⊔ b) + weightedDim m (a ⊓ b) = weightedDim m a + weightedDim m b := by
  unfold weightedDim
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sup_apply, Pi.inf_apply, ← mul_add, ← add_div, ← Nat.cast_add,
    Submodule.finrank_sup_add_finrank_inf_eq]

def planes : Measure (α × α → Plane) where
  d := weightedDim m
  unit := by
    simpa [weightedDim, finrank_prod] using total_weight m total
  positive a := Finset.sum_nonneg fun i _ => mul_nonneg (m.positive i) (by positivity)
  mono := by
    intro a b h
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (m.positive i)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono (h i))) (by norm_num)
  modular := weight_modular m

def selectAxes (f : α → Bool) (x : α × α) := maskPlane (f x.1) (f x.2)

omit [Fintype α] in
theorem select_meet (f g : α → Bool) :
    selectAxes f ⊓ selectAxes g = selectAxes (fun a => f a && g a) := by
  funext x
  exact mask_inter _ _ _ _

theorem select_rank (f : α → Bool) :
    (planes m total).d (selectAxes f) = event v f := by
  change weightedDim m (selectAxes f) = _
  change ∑ i, m.weight i * (planeDim (selectAxes f i) / 2) = _
  simp only [selectAxes,mask_dim]
  rw [average_pair m (fun a => if f a then 1 else 0)]
  simp [event,mul_ite]

theorem slant_size : (planes m total).d (fun _ => slant) = 1/2 := by
  change weightedDim m (fun _ => slant) = _
  simp only [weightedDim, slant_rank, Nat.cast_one, ← Finset.sum_mul, total_weight m total]
  ring

theorem slant_zero (f : α → Bool)
    (single : ∀ x, m.weight x ≠ 0 → (f x.1 && f x.2) = false) :
    (planes m total).d ((fun _ => slant) ⊓ selectAxes f) = 0 := by
  change weightedDim m _ = _
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : m.weight x = 0
  · simp [h]
  · change m.weight x * (planeDim (slant ⊓ maskPlane (f x.1) (f x.2)) / 2) = _
    rw [slant_meet, single x h]
    simp [planeDim]

theorem slant_half (f : α → Bool) (together : ∀ x, m.weight x ≠ 0 → f x.1 = f x.2) :
    (planes m total).d ((fun _ => slant) ⊓ selectAxes f) = event v f / 2 := by
  rw [← select_rank m total]
  change weightedDim m _ = weightedDim m _ / 2
  unfold weightedDim
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : m.weight x = 0
  · simp [h]
  · change m.weight x * (planeDim (slant ⊓ maskPlane (f x.1) (f x.2)) / 2) =
      m.weight x * (planeDim (maskPlane (f x.1) (f x.2)) / 2) / 2
    rw [slant_meet, together x h, mask_dim]
    cases f x.2 <;> simp [planeDim, slant_rank]
    ring

end
end History
