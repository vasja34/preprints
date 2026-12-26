module

public import SmithLayers.Ties
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

noncomputable section
namespace SmithLayers.Euclid

open SmithLayers.Integral Matrix
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  {M N : Matrix E B ℤ} {i : E} {j : B}

def key (x : ℤ) : WithTop ℕ := if x = 0 then ⊤ else x.natAbs

theorem orient {x y : ℤ} (o : x ∣ y ∨ y ∣ x) (h : key x ≤ key y) : x ∣ y := by
  rcases o with d|d
  · exact d
  by_cases hy : y = 0
  · rw [hy];exact dvd_zero _
  by_cases hx : x = 0
  · simp [key,hx,hy] at h
  have k : x.natAbs ≤ y.natAbs := by simpa [key,hx,hy] using h
  have l := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr d)
  rw [← Int.natAbs_dvd_natAbs,le_antisymm k l]

variable {q t : B → ℤ}

def arrange (q : B → ℤ) : Fin (Fintype.card B) ≃ B :=
  let e := (Fintype.equivFin B).symm
  (Tuple.sort (key ∘ q ∘ e)).trans e

omit [DecidableEq B] in
theorem monotone_dvd (o : OrderedFactors q) (i j : Fin (Fintype.card B)) (h : i ≤ j) :
    q (arrange q i) ∣ q (arrange q j) :=
  orient (o.2 _ _) (Tuple.monotone_sort (key ∘ q ∘ (Fintype.equivFin B).symm) h)

omit [DecidableEq E] in
theorem sorted_smith (g : Smith M q) : Smith M (q ∘ arrange q) := by
  refine ⟨(g.1.reform.trans (rename_diag q (arrange q))).rectangular,?_,?_⟩
  · exact fun x => g.2.1 _
  exact fun x y => g.2.2 _ _

omit [DecidableEq E] in
theorem tie_independent (g : Smith M q) (k : Smith M t) :
    q ∘ arrange q = t ∘ arrange t :=
  unique_chain (sorted_smith g) (sorted_smith k) (monotone_dvd g.2) (monotone_dvd k.2)

end SmithLayers.Euclid
