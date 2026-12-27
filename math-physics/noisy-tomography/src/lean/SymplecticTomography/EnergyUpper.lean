import SymplecticTomography.EnergyLower
import SymplecticTomography.Columns
import SymplecticTomography.Separator
import SymplecticTomography.Plans

/-! A fixed prefix of d integer readings and one adaptive separator. -/

noncomputable section
open Matrix Set

namespace SymplecticTomography

variable {ι : Type} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
theorem upper_ext {A B : Sq ι} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (he : ∀ i j, i ≤ j → A i j = B i j) : A = B := by
  ext i j
  rcases le_total i j with h | h
  · exact he i j h
  · exact (congrArg (fun M : Sq ι => M j i) ha).trans
      ((he j i h).trans (congrArg (fun M : Sq ι => M j i) hb).symm)

theorem model_cases {G : Form ι} (hG : G ∈ model ι) :
    ∃ A S : Sq ι, A.PosDef ∧ Sᵀ = S ∧ G = assemble A S :=
  ⟨_, _, leading_pos hG, (decompose hG).1, (decompose hG).2.symm⟩

theorem model_pair {G H : Form ι} (hG : G ∈ model ι) (hH : H ∈ model ι)
    (he : G.toBlocks₁₁ = H.toBlocks₁₁) :
    ∃ A S T : Sq ι, A.PosDef ∧ Sᵀ = S ∧ Tᵀ = T ∧ G = assemble A S ∧ H = assemble A T :=
  ⟨_, _, _, leading_pos hG, (decompose hG).1, (decompose hH).1,
    (decompose hG).2.symm, by rw [he]; exact (decompose hH).2.symm⟩

namespace Quadratic

abbrev Ix (i : ι) : Phase ι := .inl i
abbrev Iy (i : ι) : Phase ι := .inr i

def first (a : Up ι) : Grid (Phase ι) :=
  if a.val.1 = a.val.2 then unitLabel (Ix a.val.1)
  else unitLabel (Ix a.val.1) + unitLabel (Ix a.val.2)

def second (a : Up ι) : Grid (Phase ι) :=
  if a.val.1 = a.val.2 then unitLabel (Iy a.val.2)
  else unitLabel (Ix a.val.1) + unitLabel (Iy a.val.2)

def initial (ι : Type) [Fintype ι] [LinearOrder ι] : List (Grid (Phase ι)) :=
  schedule first ++ schedule second

theorem initial_length : (initial ι).length = budget ι := by
  rw [initial, List.length_append, schedule_length, schedule_length, ← two_mul, up_card]

theorem initial_data {G H : Form ι} (hG : G ∈ model ι) (hH : H ∈ model ι)
    (he : ∀ q ∈ initial ι, integerEnergy q G = integerEnergy q H) :
    G.toBlocks₁₁ = H.toBlocks₁₁ ∧ (∀ j, G (Iy j) (Iy j) = H (Iy j) (Iy j)) ∧
    (∀ i j, i < j → G (Ix i) (Iy j) = H (Ix i) (Iy j)) := by
  have h₁ (a : Up ι) := he (first a) (List.mem_append_left _ (in_schedule _ a))
  have h₂ (a : Up ι) := he (second a) (List.mem_append_right _ (in_schedule _ a))
  have hx (i : ι) : G (Ix i) (Ix i) = H (Ix i) (Ix i) := by
    simpa [first, integerEnergy] using h₁ ⟨(i,i), le_rfl⟩
  have hy (i : ι) : G (Iy i) (Iy i) = H (Iy i) (Iy i) := by
    simpa [second, integerEnergy] using h₂ ⟨(i,i), le_rfl⟩
  refine ⟨upper_ext (symmetric (leading_pos hG)) (symmetric (leading_pos hH)) ?_, hy, ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hs
    · exact hx i
    have hf := h₁ ⟨(i,j), hs.le⟩
    simp only [first, ite_eq_right hs.ne, integerEnergy, real_add, real_unit,
      energy_add (symmetric hG.1), energy_add (symmetric hH.1), energy_axis, pair_axis, hx] at hf
    change G (Ix i) (Ix j) = H (Ix i) (Ix j)
    linarith
  · intro i j hij
    have hf := h₂ ⟨(i,j), hij.le⟩
    simp only [second, ite_eq_right hij.ne, integerEnergy, real_add, real_unit,
      energy_add (symmetric hG.1), energy_add (symmetric hH.1), energy_axis, pair_axis, hx, hy] at hf
    linarith

def bits (G : Form ι) (j : ι) := branch G.toBlocks₁₁ j ((shear G).col j)

theorem recover_bits {G H : Form ι} (hG : G ∈ model ι) (hH : H ∈ model ι)
    (he : ∀ q ∈ initial ι, integerEnergy q G = integerEnergy q H)
    (hb : bits G = bits H) : G = H := by
  obtain ⟨ha, hy, hm⟩ := initial_data hG hH he
  obtain ⟨A,S,T,hA,hS,hT,rfl,rfl⟩ := model_pair hG hH ha
  suffices h : S = T by rw [h]
  apply symmetric_agree hS hT
  intro j ht
  apply one_branch (j := j) hA ht
  · intro i hi
    exact hm i j hi
  · exact add_left_cancel ((diagonal_formula hS A j).symm.trans
      ((hy j).trans (diagonal_formula hT A j)))
  · have h := congrFun hb j
    simp only [bits, shear_assemble hA] at h
    exact h

theorem remaining {t : Set (Form ι)} (ht : t ⊆ model ι)
    (hc : Consistent integerEnergy (initial ι) t) :
    t.Finite ∧ t.ncard ≤ 2 ^ Fintype.card ι := by
  have hin : InjOn bits t := fun x hx y hy hb => recover_bits (ht hx) (ht hy) (hc x hx y hy) hb
  have hb := Set.ncard_le_ncard_of_injOn bits (mapsTo_univ bits t) hin
  refine ⟨Set.Finite.of_injOn (mapsTo_univ bits t) hin finite_univ, ?_⟩
  simpa only [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool] using hb

end Quadratic

theorem energy_upper :
    Solves (integerEnergy (ι := Phase ι)) id (budget ι + 1) (model ι) := by
  rw [Nat.add_comm, ← Quadratic.initial_length]
  apply scheduled
  intro t ht hc
  obtain ⟨v, hv⟩ := integer_separator (Quadratic.remaining ht hc).1
    (fun _ hG => symmetric (ht hG).1)
  exact .ask v fun _ => .done fun _ hx _ hy => hv hx.1 hy.1 (hx.2.trans hy.2.symm)

theorem energy_optimal [Nonempty ι] (n : ℕ) :
    Solves (integerEnergy (ι := Phase ι)) id n (model ι) ↔ budget ι + 1 ≤ n := by
  refine ⟨fun h => ?_, fun h => energy_upper.extend h⟩
  by_contra! hn
  apply energy_lower (ι := ι)
  exact (h.extend (Nat.le_of_lt_succ hn)).simulate fun q =>
    ⟨realLabel q, fun _ _ _ _ he => he⟩

end SymplecticTomography

