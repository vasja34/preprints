module

public import SmithLayers.Axes

@[expose] public section

noncomputable section
namespace SmithLayers.Equal

open Finset SmithLayers.Integral SmithLayers.Tensor
variable {a b c d e n j k m : ℕ} {T : Mask}
open Matrix hiding swap

theorem reflect_primitive {G : Type} [AddCommGroup G] (H : AddSubgroup G) (f : G →+ G)
    (s : Function.Involutive f) (p : Primitive (H.map f)) : Primitive H := by
  intro x m
  obtain ⟨k,g,v⟩ := (sat_iff H x).mp m
  have e := p ((sat_iff _ (f x)).mpr ⟨k,g,k • x,v,map_zsmul f k x⟩)
  obtain ⟨y,h,z⟩ := e
  exact s.injective z ▸ h

def flip (n : ℕ) (u : Plane) : Vector n →+ Vector n :=
  (power (fun _ => u)).mulVecLin.toAddMonoidHom

theorem flip_flip {u : Plane} (h : u * u = 1) (n : ℕ) :
    Function.Involutive (flip n u) := by
  intro f
  change power (fun _ => u) *ᵥ power (fun _ => u) *ᵥ f = f
  rw [mulVec_mulVec,power_left (fun _ => h),one_mulVec]

def summand (n a : ℕ) (u : Plane) :=
  columns (Tensor.slice (fun _ => u) (labels n a))

theorem move (n a : ℕ) (u v w i j : Plane) (l : i * (u * v) = 1) (r : j * w = 1)
    (z : ℤ) (e : ∀ x, w x false = z * (u*v) x false)
    (g : ∀ x, (u*v) x false = z * w x false) :
    (summand n a v).map (flip n u) = summand n a w := by
  have p : (summand n a v).map (flip n u) =
      columns (power (fun _ => u) * Tensor.slice (fun _ => v) (labels n a)) := by
    ext f
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(mulVec_mulVec _ _ _).symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,mulVec_mulVec _ _ _⟩
  erw [p,mul_slice]
  exact change_line Subtype.val_injective (lower n a) (u' := fun _ => i) (v' := fun _ => j)
    (fun _ => l) (fun _ => r) (fun _ => ⟨z,e⟩) (fun _ => ⟨z,g⟩)

def exchange : Plane := Matrix.of fun i j => if j then (if i then -1 else 0) else 1

theorem ex_sq : exchange * exchange = 1 := by decide

def other := swap * exchange * swap

theorem change_first (n a b c : ℕ) :
    (cuts n a b c).map (flip n exchange) = cuts n c b a := by
  change ((summand n a 1 ⊔ summand n b swap) ⊔ summand n c (step 1)).map _ = _
  rw [AddSubgroup.map_sup, AddSubgroup.map_sup,
    move n a exchange 1 (step 1) exchange (step (-1)) (by decide) (by decide) 1 (by decide) (by decide),
    move n b exchange swap swap (swap * exchange) swap (by decide) (by decide) (-1) (by decide) (by decide),
    move n c exchange (step 1) 1 (step (-1) * exchange) 1 (by decide) (by decide) 1 (by decide) (by decide),
    sup_comm,←sup_assoc,sup_right_comm]
  rfl

theorem change_second (n a b c : ℕ) :
    (cuts n a b c).map (flip n other) = cuts n a c b := by
  change ((summand n a 1 ⊔ summand n b swap) ⊔ summand n c (step 1)).map _ = _
  rw [AddSubgroup.map_sup, AddSubgroup.map_sup,
    move n a other 1 1 other 1 (by decide) (by decide) (-1) (by decide) (by decide),
    move n b other swap (step 1) (swap * other) (step (-1)) (by decide) (by decide) 1 (by decide) (by decide),
    move n c other (step 1) swap (step (-1) * other) swap (by decide) (by decide) 1 (by decide) (by decide),
    sup_right_comm]
  rfl

/-- Brox's equal-weight comparison, including unequal cutoffs and empty intervals. -/
theorem equal_weights (n a b c : ℕ) : Primitive (cuts n a b c) := by
  by_cases p : c ≤ a ∧ c ≤ b
  · rw [cuts_eq n p.1 p.2]
    exact primitive_band p.1 p.2
  by_cases h : a ≤ b
  · apply reflect_primitive _ _ (flip_flip ex_sq n)
    rw [change_first,cuts_eq n (show a ≤ c by omega) h]
    exact primitive_band (by omega) h
  apply reflect_primitive _ _ (flip_flip (u:=other) (by decide) n)
  rw [change_second,cuts_eq n (show b ≤ a by omega) (show b ≤ c by omega)]
  exact primitive_band (by omega) (by omega)

end SmithLayers.Equal
