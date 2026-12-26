module

public import SmithLayers.Accepted

@[expose] public section

noncomputable section
namespace SmithLayers.Euclid

open SmithLayers.Integral Matrix
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  {M N : Matrix E B ℤ} {i : E} {j : B}
variable {n : ℕ} {q t : Fin n → ℤ}

def partialProduct (q : Fin n → ℤ) (k : ℕ) (h : k ≤ n) :=
  ∏ a, q (Fin.castLE h a)

theorem partial_product_next (q : Fin n → ℤ) (i : Fin n) :
    partialProduct q (i.val+1) i.isLt = partialProduct q i.val i.isLt.le * q i := by
  unfold partialProduct
  rw [Fin.prod_univ_castSucc]
  rfl

theorem after_zero (s : ∀ i j, i ≤ j → q i ∣ q j) (i : Fin n)
    (h : partialProduct q i.val i.isLt.le = 0) : q i = 0 := by
  obtain ⟨a,_,z⟩ := Finset.prod_eq_zero_iff.mp h
  have d := s _ i (show Fin.castLE i.isLt.le a ≤ i from a.isLt.le)
  rwa [z,zero_dvd_iff] at d

omit [DecidableEq E] in
theorem unique_chain (g : Smith M q) (l : Smith M t)
    (s : ∀ i j, i ≤ j → q i ∣ q j) (r : ∀ i j, i ≤ j → t i ∣ t j) : q = t := by
  have e (k : ℕ) (h : k ≤ n) : partialProduct q k h = partialProduct t k h := by
    obtain ⟨a,u⟩ := initial_divisor g s h
    obtain ⟨b,v⟩ := initial_divisor l r h
    exact Int.dvd_antisymm a b ((v _).mp ((u _).mpr (dvd_refl _)))
      ((u _).mp ((v _).mpr (dvd_refl _)))
  funext i
  have h := e _ i.isLt
  rw [partial_product_next,partial_product_next,← e i.val i.isLt.le] at h
  by_cases z : partialProduct q i.val i.isLt.le = 0
  · exact (after_zero s i z).trans (after_zero r i ((e _ _).symm.trans z)).symm
  exact mul_left_cancel₀ z h

end SmithLayers.Euclid
