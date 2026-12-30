import Mathlib.Data.Fintype.Card

namespace Codon
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- thm:feedback|Two distinct members of a five-element family escape three exclusions -/
theorem five_survive : ∀ a b d : Fin 5, ∃ i j : Fin 5, i ≠ j ∧
    (i ≠ a ∧ i ≠ b ∧ i ≠ d) ∧ (j ≠ a ∧ j ≠ b ∧ j ≠ d) := by decide +kernel

variable {M R : Type}

/-- thm:feedback|The three successive observed rows, with choices depending on earlier observations -/
def Trace (f : Fin 5 → M → R) (a : M) (b : R → M) (d : R → R → M) (i : Fin 5) :=
  let x := f i a
  let y := f i (b x)
  (x,y,f i (d x y))

/-- thm:feedback|If every row has at most one exception then no adaptive three-row strategy separates all five -/
theorem three_fail (f : Fin 5 → M → R) (out : M → Fin 5) (common : M → R)
    (h : ∀ i m, i ≠ out m → f i m = common m)
    (a : M) (b : R → M) (d : R → R → M) :
    ∃ i j, i ≠ j ∧ Trace f a b d i = Trace f a b d j := by
  let u := b (common a)
  let v := d (common a) (common u)
  obtain ⟨i,j,ne,p,q⟩ := five_survive (out a) (out u) (out v)
  have one (k : Fin 5) (ok : k ≠ out a ∧ k ≠ out u ∧ k ≠ out v) :
      Trace f a b d k = (common a, common u, common v) := by
    unfold Trace
    simp only [h k a ok.1]
    change (common a, f k u, f k (d (common a) (f k u))) = _
    rw [h k u ok.2.1]
    exact congrArg (fun z => (common a, common u,z)) (h k v ok.2.2)
  exact ⟨i,j,ne,(one i p).trans (one j q).symm⟩

end Codon
