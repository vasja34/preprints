module

public import OneTail.Rank

@[expose] public section
noncomputable section
namespace OneTail


variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

def apply_row (a : I → K) (x : I → V) : V := ∑ i, a i • x i

/-- A homogeneous presentation, with zero rows also permitted. -/
def solution (B : J → I → K) (A : I → Submodule K V) (x : I → V) : Prop :=
  (∀ i, x i ∈ A i) ∧ ∀ j, apply_row (B j) x = 0

def scalar (B : J → I → K) (active : I → Prop) (x : I → K) : Prop :=
  (∀ i, ¬active i → x i = 0) ∧ ∀ j, apply_row (B j) x = 0

theorem row_map {W : Type*} [AddCommGroup W] [Module K W]
    (a : I → K) (x : I → V) (f : V →ₗ[K] W) :
    f (apply_row a x) = apply_row a (fun i => f (x i)) := by
  simp [apply_row,map_sum]

theorem row_point (a x : I → K) (z : V) :
    apply_row a (fun i => x i • z) = apply_row a x • z := by
  simp only [apply_row, Finset.sum_smul, smul_smul, smul_eq_mul]

theorem lift_scalar (B : J → I → K) (A : I → Submodule K V)
    (active : I → Prop) (x : I → K) (z : V)
    (hx : scalar B active x) (hz : ∀ i, active i → z ∈ A i) :
    solution B A (fun i => x i • z) := by
  constructor
  · intro i
    by_cases h : active i
    · exact (A i).smul_mem _ (hz i h)
    · change x i • z ∈ A i
      rw [hx.1 i h, zero_smul]
      exact (A i).zero_mem
  · intro j
    rw [row_point,hx.2 j,zero_smul]

theorem scalar_image (B : J → I → K) (A : I → Submodule K V)
    (active : I → Prop) (v : I → V) (f : V →ₗ[K] K)
    (hv : solution B A v) (dead : ∀ i, ¬active i → ∀ z ∈ A i, f z = 0) :
    scalar B active (fun i => f (v i)) := by
  constructor
  · exact fun i hi => dead i hi (v i) (hv.1 i)
  · intro j
    rw [←row_map,hv.2 j,map_zero]

/-- The scalar row can already include a dual output coordinate.
No finite-dimensional assumption on the carrier is needed. -/
theorem upper_coordinate (B : J → I → K) (A : I → Submodule K V)
    (active : I → Prop) (v : I → V) (T : I → K) (π : V →ₗ[K] V)
    (H : Submodule K V) (hv : solution B A v)
    (dead : ∀ i, ¬active i → ∀ z ∈ A i, π z ∈ H)
    (vanish : ∀ x, scalar B active x → apply_row T x = 0) :
    π (apply_row T v) ∈ H := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=H),
      Submodule.mem_dualCoannihilator]
  intro f hf
  have ann := (Submodule.mem_dualAnnihilator f).mp hf
  change (f.comp π) (apply_row T v) = 0
  rw [row_map]
  exact vanish _ (scalar_image B A active v (f.comp π) hv
    (fun i hi z hz => ann _ (dead i hi z hz)))

end OneTail
