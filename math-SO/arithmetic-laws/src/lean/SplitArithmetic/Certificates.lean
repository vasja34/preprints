import SplitArithmetic.Columns

/-! A witness for the entire stationary image uses two stationary
columns and one divisibility check per name. Completeness of the check
uses the freeness of the quotient in the chart. -/
namespace SplitArithmetic
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : ArrayZ ι} {q : Label ι} {m : ℤ}

def boundsImage (P : ArrayZ ι) (q : Label ι) (m : ℤ) (g : Col ι →ₗ[ℤ] ℤ) :=
  ∀ j, m ∣ (q (piece j)).2 - g (boundary P (piece j))

theorem split_relations (c : Chart P q) {x y : Col ι} (a : q x = right) (b : q y = up) :
    ∃ F : Col ι →ₗ[ℤ] Col ι, ∀ z, boundary P (F z) = z - axes x y (q z) := by
  have r (j : ι) : ∃ z, piece j - axes x y (q (piece j)) = boundary P z := by
    rw [← c.exactness, map_sub, sub_eq_zero]
    change q (piece j) = q ((q (piece j)).1 • x + (q (piece j)).2 • y)
    rw [map_add, map_zsmul, map_zsmul, a, b]
    ext <;> simp [right, up]
  choose v hv using r
  have eq : relations P ∘ₗ weights v = LinearMap.id - axes x y ∘ₗ q :=
    linear_columns fun i => by
      rw [LinearMap.comp_apply, weights_single]
      exact (hv i).symm
  exact ⟨weights v, fun z => congrArg (fun f : Col ι →ₗ[ℤ] Col ι => f z) eq⟩

theorem recover_columns (f : Frame P q m) :
    ∃ g, boundsImage P q m g := by
  obtain ⟨x, a⟩ := f.onto right
  obtain ⟨y, b⟩ := f.onto up
  obtain ⟨F, h⟩ := split_relations f.toChart a b
  refine ⟨LinearMap.snd ℤ ℤ ℤ ∘ₗ q ∘ₗ F, fun i => ?_⟩
  let z := piece i
  have e : q (boundary P z) = 0 := (f.exactness _).mpr ⟨z, rfl⟩
  have k := h (boundary P z)
  rw [e, map_zero, sub_zero] at k
  have st : P *ᵥ (z - F (boundary P z)) = z - F (boundary P z) := by
    rw [mulVec_sub, sub_eq_sub_iff_add_eq_add]
    unfold boundary at k ⊢
    exact (add_comm _ _).trans (sub_eq_sub_iff_add_eq_add.mp k)
  have h₀ := (f.stationary _).mp ⟨_, st, rfl⟩
  rw [map_sub] at h₀
  exact h₀

theorem all_columns {g} (h : boundsImage P q m g) {x : Col ι} (st : P *ᵥ x = x) :
    m ∣ (q x).2 := by
  let w := fun i => (q (piece i)).2 - g (boundary P (piece i))
  have e : LinearMap.snd ℤ ℤ ℤ ∘ₗ q - g ∘ₗ relations P = weights w := by
    apply linear_columns
    intro i
    rw [weights_single]
    rfl
  have e₁ : (q x).2 - g (x - P *ᵥ x) = weights w x :=
    congrArg (fun f : Col ι →ₗ[ℤ] ℤ => f x) e
  rw [st, sub_self, map_zero, sub_zero] at e₁
  rw [e₁]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (h i) (x i))

theorem certify (c : Chart P q) (sgn : 0 ≤ m) (u : mark P q right)
    (e : mark P q (0,m)) {g} (h : boundsImage P q m g) : Frame P q m := by
  refine ⟨c, sgn, ?_⟩
  rintro ⟨a,b⟩
  constructor
  · rintro ⟨x,hx,k⟩
    rw [← k]
    exact all_columns h hx
  · intro hb
    change m ∣ b at hb
    obtain ⟨l,rfl⟩ := hb
    simpa [right, mul_comm] using combine_mark (scale_mark u a) (scale_mark e l)

end SplitArithmetic
