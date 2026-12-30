import Sliding.Code

namespace Sliding
set_option maxHeartbeats 1000000

/-- thm:eight|Within one suffix and reply, parity distinguishes possible first bases -/
theorem left_bit : ∀ a e b c : Fin 4, code a b c = code e b c →
    a.val % 2 = e.val % 2 → a = e := by decide +kernel

/-- thm:eight|Two-bit tag for the final ordered pair of bases -/
def tailTag (c d : Fin 4) := (2*c.val+d.val) % 4

/-- thm:eight|Known first base and final reply make the two-bit tag injective -/
theorem right_bits : ∀ b c d g h : Fin 4, code b c d = code b g h →
    tailTag c d = tailTag g h → c = g ∧ d = h := by decide +kernel

/-- thm:eight|A three-bit identifier inside a fibre at width n plus two -/
def slot (n : ℕ) (x : ℕ → Fin 4) : Fin 8 :=
  ⟨4*((x 0).val%2) + tailTag (x (n+2)) (x (n+3)), by unfold tailTag; omega⟩

/-- thm:eight|At every width at least two, the three-bit identifier resolves all positions -/
theorem separate (n : ℕ) {x z : ℕ → Fin 4} {y : ℕ → ℕ}
    (u : Fits code y (n+2) x) (v : Fits code y (n+2) z) (e : slot n x = slot n z) :
    ∀ i < n+4, x i = z i := by
  have h := congrArg Fin.val e
  change 4*((x 0).val%2) + tailTag (x (n+2)) (x (n+3)) =
    4*((z 0).val%2) + tailTag (z (n+2)) (z (n+3)) at h
  unfold tailTag at h
  have mid := interior code fixed u v
  have last := (u (n+1) (by omega)).trans (v (n+1) (by omega)).symm
  unfold ask at last
  rw [mid n (by omega)] at last
  have ends := right_bits (z (n+1)) (x (n+2)) (x (n+3)) (z (n+2)) (z (n+3)) last (by unfold tailTag; omega)
  have positive (i : ℕ) (hi : 0 < i) (hi' : i < n+4) : x i = z i := by
    by_cases g : i = n+3
    · rw [g]; exact ends.2
    by_cases f : i = n+2
    · rw [f]; exact ends.1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact mid j (by omega)
  intro i hi
  by_cases t : i = 0
  · subst i
    have first := (u 0 (by omega)).trans (v 0 (by omega)).symm
    unfold ask at first
    rw [positive 1 (by omega) (by omega),positive 2 (by omega) (by omega)] at first
    exact left_bit _ _ _ _ first (by omega)
  exact positive i (by omega) hi

/-- thm:eight|Any finite collection of distinct words with the same report has size at most eight -/
theorem limit {I : Type} [Fintype I] (n : ℕ) (y : ℕ → ℕ) (w : I → ℕ → Fin 4)
    (allFit : ∀ i, Fits code y (n+2) (w i))
    (distinct : ∀ i j, (∀ k < n+4, w i k = w j k) → i = j) :
    Fintype.card I ≤ 8 := by
  have e : Function.Injective (fun i => slot n (w i)) :=
    fun i j h => distinct i j (separate n (allFit i) (allFit j) h)
  simpa using Fintype.card_le_of_injective _ e

/-- thm:eight|Eight named words with a run of G between the two ends -/
def family (n : ℕ) (i : Fin 8) (j : ℕ) : Fin 4 :=
  if j = 0 then (if i.val < 4 then 2 else 1)
  else if j = n+3 then ⟨i.val%4,by omega⟩ else 3

/-- thm:eight|Every word in this family gives arginine then only glycine -/
theorem same_record (n : ℕ) (i : Fin 8) :
    Fits code (fun j => if j = 0 then 18 else 7) (n+2) (family n i) := by
  have gly : ∀ d : Fin 4, code 3 3 d = 7 := by decide +kernel
  have mid (t : ℕ) (ht : 0 < t) (u : t < n+3) : family n i t = 3 := by
    simp [family,ht.ne',u.ne]
  intro j hj
  unfold ask
  by_cases h : j = 0
  · subst j
    rw [mid 1 (by omega) (by omega),mid 2 (by omega) (by omega)]
    by_cases g : i.val < 4
    · simp [family,g]; decide +kernel
    · simp [family,g]; decide +kernel
  rw [mid j (by omega) (by omega),mid (j+1) (by omega) (by omega)]
  simpa only [ite_eq_right h] using gly (family n i (j+2))

/-- thm:eight|The eight indices give pairwise distinct finite words for every width -/
theorem distinct_words (n : ℕ) (i j : Fin 8)
    (h : ∀ k < n+4, family n i k = family n j k) : i = j := by
  have a := h 0 (by omega)
  have b := h (n+3) (by omega)
  simp [family] at a b
  apply Fin.ext
  split at a <;> split at a <;> first | contradiction | omega

end Sliding
