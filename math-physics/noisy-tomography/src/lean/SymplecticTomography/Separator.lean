import SymplecticTomography.Geometry

/-! One common integer label for a finite family, with no coefficient bound. -/
noncomputable section
open Set Filter Matrix Polynomial

namespace SymplecticTomography

abbrev Grid (ι : Type) := ι → ℤ

def realLabel {ι : Type} (v : Grid ι) : Vec ι := fun i => (v i : ℝ)
def unitLabel {ι : Type} [DecidableEq ι] (i : ι) : Grid ι := Pi.single i 1

@[simp] theorem real_unit {ι : Type} [DecidableEq ι] (i : ι) :
    realLabel (unitLabel i) = axis i := by
  ext j
  simp [axis, unitLabel, realLabel, Pi.single_apply, apply_ite]

@[simp] theorem real_add {ι : Type} (u v : Grid ι) :
    realLabel (u + v) = realLabel u + realLabel v := by
  ext; simp [realLabel]

variable {ι : Type} [Fintype ι] {A B : Sq ι}

def integerEnergy (v : Grid ι) := energy (realLabel v)

theorem integer_direction (hA : Aᵀ = A) (hB : Bᵀ = B) (hne : A ≠ B) :
    ∃ v, integerEnergy v A ≠ integerEnergy v B := by
  classical
  by_contra! h
  apply hne
  have he i : A i i = B i i := by simpa [integerEnergy] using h (unitLabel i)
  ext i j
  have ht := h (unitLabel i + unitLabel j)
  simp only [integerEnergy, real_add, real_unit, energy_add hA, energy_add hB,
    energy_axis, he, pair_axis] at ht
  linarith

def along (v w : Grid ι) (n : ℕ) : Grid ι := fun i => v i + (n : ℤ) * (w i - v i)

omit [Fintype ι] in
theorem real_along (v w : Grid ι) (n : ℕ) :
    realLabel (along v w n) = realLabel v + (n : ℝ) • (realLabel w - realLabel v) := by
  ext; simp [realLabel, along]

def alongPoly (A : Sq ι) (u z : Vec ι) : ℝ[X] :=
  C (energy u A) + X * C (pair A u z + pair A z u) + X^2 * C (energy z A)

theorem along_eval (A : Sq ι) (u z : Vec ι) (t : ℝ) :
    (alongPoly A u z).eval t = energy (u + t • z) A := by
  simp only [alongPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow, energy, pair_add_l,
    pair_add_r, pair_smul_l, pair_smul_r]
  ring

theorem avoids_collision (v w : Grid ι)
    (h : integerEnergy v A ≠ integerEnergy v B ∨ integerEnergy w A ≠ integerEnergy w B) :
    ∀ᶠ n : ℕ in atTop, integerEnergy (along v w n) A ≠ integerEnergy (along v w n) B := by
  let z := realLabel w - realLabel v
  let p := alongPoly A (realLabel v) z - alongPoly B (realLabel v) z
  have ev (t : ℝ) : p.eval t =
      energy (realLabel v + t • z) A - energy (realLabel v + t • z) B := by
    rw [show p = _ from rfl, eval_sub, along_eval, along_eval]
  have hn : p ≠ 0 := by
    intro hp
    rcases h with h | h
    · apply h
      simpa [hp, sub_eq_zero, integerEnergy] using (ev 0).symm
    · apply h
      simpa [hp, z, sub_eq_zero, integerEnergy] using (ev 1).symm
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Polynomial.eventually_atTop_not_isRoot hn)] with n hn'
  intro he
  apply hn'
  rw [IsRoot, ev, sub_eq_zero]
  simp only [integerEnergy, real_along] at he
  exact he

theorem simultaneous (V : Finset (Sq ι × Sq ι))
    (h : ∀ p ∈ V, ∃ v, integerEnergy v p.1 ≠ integerEnergy v p.2) :
    ∃ v, ∀ p ∈ V, integerEnergy v p.1 ≠ integerEnergy v p.2 := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p V _ ih =>
    obtain ⟨w, hw⟩ := h p (Finset.mem_insert_self ..)
    obtain ⟨v, hv⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    have ht : ∀ᶠ n : ℕ in atTop, ∀ a ∈ insert p V,
        integerEnergy (along v w n) a.1 ≠ integerEnergy (along v w n) a.2 := by
      rw [eventually_all_finset]
      intro a ha
      apply avoids_collision
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inr hw
      · exact Or.inl (hv a ha)
    obtain ⟨n, hn⟩ := ht.exists
    exact ⟨along v w n, hn⟩

theorem integer_separator {s : Set (Sq ι)} (hs : s.Finite) (h : ∀ G ∈ s, Gᵀ = G) :
    ∃ v : Grid ι, InjOn (integerEnergy v) s := by
  classical
  let p := (hs.prod hs).toFinset.filter fun z => z.1 ≠ z.2
  obtain ⟨v, hv⟩ := simultaneous p (by
    intro a ha
    have ht := Finset.mem_filter.mp ha
    have hm := (hs.prod hs).mem_toFinset.mp ht.1
    exact integer_direction (h a.1 hm.1) (h a.2 hm.2) ht.2)
  refine ⟨v, fun A hA B hB he => ?_⟩
  by_contra hn
  exact hv (A, B) (Finset.mem_filter.mpr ⟨(hs.prod hs).mem_toFinset.mpr ⟨hA,hB⟩, hn⟩) he

end SymplecticTomography

