module

public import SmithLayers.Bezout

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

/-! Choose the smallest nonzero entry attainable within a finite set of
positions. A two-by-two Bézout operation forces it to divide the rest. -/

open Finset
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E]

def withinSet (s : Finset D) (m : ℕ) (q t : D → ℕ) : Prop :=
  Reform (natDiag q) (natDiag t) ∧ (∀ i ∉ s, t i = q i) ∧ (∀ i ∈ s, m ∣ t i)

theorem first_factor (s : Finset D) (m : ℕ) (q : D → ℕ)
    (h : ∀ i ∈ s, m ∣ q i) (nz : ∃ i ∈ s, 0 < q i) :
    ∃ t, withinSet s m q t ∧ ∃ i ∈ s, 0 < t i ∧ ∀ j ∈ s, t i ∣ t j := by
  classical
  let P := fun k => 0 < k ∧ ∃ t, withinSet s m q t ∧ ∃ i ∈ s, t i = k
  have ex : ∃ k, P k := by
    obtain ⟨i,hi,a⟩ := nz
    exact ⟨q i,a,q,⟨Reform.self _,fun _ _ => rfl,h⟩,i,hi,rfl⟩
  obtain ⟨pos,t,b,i,hi,e⟩ := Nat.find_spec ex
  have a : 0 < t i := e.symm ▸ pos
  refine ⟨t,b,i,hi,a,?_⟩
  intro j hj
  by_cases u : i = j
  · rw [u]
  obtain ⟨w,d,l⟩ := gcd_pair t u a
  let g := (t i).gcd (t j)
  let y := replaceTwo t i j g w
  have c : withinSet s m q y := by
    refine ⟨b.1.trans l,?_,?_⟩
    · intro r hr
      have ri : r ≠ i := fun e => hr (e.symm ▸ hi)
      have rj : r ≠ j := fun e => hr (e.symm ▸ hj)
      simpa only [y,replaceTwo,ri,rj,↓reduceIte] using b.2.1 r hr
    intro r hr
    have v : m ∣ g := Nat.dvd_gcd (b.2.2 i hi) (b.2.2 j hj)
    unfold y replaceTwo
    split_ifs
    · exact v
    · exact v.trans d
    · exact b.2.2 r hr
  have k : P g := ⟨Nat.gcd_pos_of_pos_left _ a, y,c,i,hi,by simp [y,replaceTwo]⟩
  exact Nat.gcd_eq_left_iff_dvd.mp
    (le_antisymm (Nat.gcd_le_left _ a) (e.le.trans (Nat.find_min' ex k)))

theorem order_set (s : Finset D) (q : D → ℕ) (m : ℕ) (h : ∀ i ∈ s, m ∣ q i) :
    ∃ t, withinSet s m q t ∧ ∀ i ∈ s, ∀ j ∈ s, t i ∣ t j ∨ t j ∣ t i := by
  classical
  induction s using Finset.strongInductionOn generalizing q m with
  | _ s ih =>
    by_cases a : ∃ i ∈ s, 0 < q i
    · obtain ⟨t,b,i,hi,_,d⟩ := first_factor s m q h a
      obtain ⟨v,c,k⟩ := ih (s.erase i) (erase_ssubset hi) t (t i)
        (fun j hj => d j (mem_of_mem_erase hj))
      have vi : v i = t i := c.2.1 i (notMem_erase _ _)
      have vi' (r) (hr : r ∈ s) : t i ∣ v r := by
        by_cases e : r = i
        · rw [e,vi]
        exact c.2.2 r (mem_erase.mpr ⟨e,hr⟩)
      refine ⟨v,⟨b.1.trans c.1,?_,fun r hr => (b.2.2 i hi).trans (vi' r hr)⟩,?_⟩
      · intro r hr
        exact (c.2.1 r (fun e => hr (mem_of_mem_erase e))).trans (b.2.1 r hr)
      intro x hx y hy
      by_cases u : x = i
      · rw [u,vi]
        exact Or.inl (vi' _ hy)
      by_cases w : y = i
      · rw [w,vi]
        exact Or.inr (vi' _ hx)
      exact k _ (mem_erase.mpr ⟨u,hx⟩) _ (mem_erase.mpr ⟨w,hy⟩)
    refine ⟨q,⟨Reform.self _,fun _ _ => rfl,h⟩,?_⟩
    intro i hi j _
    have e : q i = 0 := Nat.eq_zero_of_not_pos (fun u => a ⟨i,hi,u⟩)
    exact Or.inr (e ▸ dvd_zero _)

theorem abs_diag (q : D → ℤ) : Reform (Matrix.diagonal q) (natDiag (fun d => (q d).natAbs)) := by
  refine Reform.test ?_
  intro G _ x
  rw [natDiag,diagonal,diagonal]
  simp only [funext_iff,Pi.zero_apply,Int.natCast_natAbs,abs_zsmul_eq_zero]

theorem smith_exists (M : Matrix E D ℤ) : ∃ q : D → ℤ, Smith M q := by
  obtain ⟨t,e⟩ := diagonal_exists M
  obtain ⟨u,a,b⟩ := order_set univ (fun d => (t d).natAbs) 1 (fun _ _ => one_dvd _)
  refine ⟨fun d => (u d : ℤ), (e.trans ((abs_diag t).trans a.1)).rectangular,
    fun _ => Int.natCast_nonneg _, ?_⟩
  intro i j
  exact (b i (mem_univ _) j (mem_univ _)).imp (Int.natCast_dvd_natCast.mpr)
    (Int.natCast_dvd_natCast.mpr)

end SmithLayers.Integral
