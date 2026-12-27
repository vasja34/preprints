import SymplecticTomography.Chart
import SymplecticTomography.Laws
import SymplecticTomography.Limits

/-! Exact languages, choice of coordinates, and postprocessing.
The axes alone suffice for both kinds of question in the mixed list. -/
noncomputable section
open Matrix Set Real

namespace SymplecticTomography

variable {α : Type} [Fintype α] [DecidableEq α]

def flip (i : α) := diagonal (fun j => if i = j then (-1 : ℝ) else 1)

theorem reflection (i : α) : (flip i)ᵀ * flip i = 1 := by
  rw [flip,diagonal_transpose,diagonal_mul_diagonal]
  ext j k
  by_cases h : j = k
  · subst k
    by_cases e : i = j <;> simp [e]
  · simp [h]

theorem unmarked {W : Sq α} (hd : ∀ i, W i i = 0)
    (hf : ∀ i, (flip i)ᵀ * W * flip i = W) : W = 0 := by
  ext i j
  by_cases h : i = j
  · subst j; exact hd i
  · have he := congrArg (fun M : Sq α => M i j) (hf i)
    simp only [flip,diagonal_transpose,mul_diagonal,diagonal_mul,h,↓reduceIte] at he
    change W i j = 0
    linarith

variable {ι : Type} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace Axes
abbrev Query (ι : Type) := Phase ι ⊕ (Phase ι × Phase ι)
def label : Query ι → Probe (Phase ι)
  | .inl i => .cut (axis i)
  | .inr (i,j) => .meet (axis i) (axis j)
def observe (q : Query ι) := readRank (label q)
def left (p : Up ι) : Query ι :=
  if p.val.1 = p.val.2 then .inl (.inl p.val.1)
  else .inr (.inl p.val.1,.inl p.val.2)
def right (p : Up ι) : Query ι := .inr (.inl p.val.1,.inr p.val.2)
def design (ι : Type) [Fintype ι] [LinearOrder ι] :=
  (schedule (left (ι := ι))) ++ schedule right

theorem length_eq : (design ι).length = budget ι := by
  rw [design,List.length_append,schedule_length,schedule_length,← two_mul,up_card]

theorem fixed : Fixed observe id (model ι) (design ι) := by
  intro G hg H hh he
  apply Mixed.fixed G hg H hh
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    have hh' := he _ (List.mem_append_left _ (in_schedule left p))
    unfold Mixed.left
    unfold left at hh'
    split
    next h' => rw [ite_eq_left h'] at hh'; exact hh'
    next h' => rw [ite_eq_right h'] at hh'; exact hh'
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact he _ (List.mem_append_right _ (in_schedule right p))

theorem optimal [Nonempty ι] (n : ℕ) :
    Solves observe id n (model ι) ↔ budget ι ≤ n := by
  constructor
  · intro h
    exact rank_lower (h.simulate fun q => ⟨label q,fun _ _ _ _ he => he⟩)
  · intro h
    apply fixed.solves.extend
    rwa [length_eq]

theorem marked [Nonempty ι] {W U V : Type} (m : Marking ι W U V) (n : ℕ) :
    Solves (fun q => m.reply (label q)) gram n univ ↔ budget ι ≤ n :=
  (m.transfer label id n).trans (optimal n)

end Axes

/-- Any scalar postprocessing of a single energy still costs one reading
in the simulating language. The postprocessor need not be continuous. -/
theorem unary_lower [Nonempty ι] {Q : Type} (v : Q → Label ι) (f : Q → ℝ → ℝ)
    (h : Solves (fun q => f q ∘ energy (v q)) id n (model ι)) : budget ι + 1 ≤ n :=
  (real_optimal n).mp (h.simulate fun q => ⟨v q,fun _ _ _ _ he => congrArg (f q) he⟩)

theorem real_cut_optimal [Nonempty ι] (n : ℕ) :
    Solves (fun v => tailRank ∘ energy v) id n (model ι) ↔ budget ι + 1 ≤ n := by
  refine ⟨unary_lower id (fun _ => tailRank), fun h => ((single_optimal n).mpr h).simulate ?_⟩
  exact fun q => ⟨realLabel q,fun _ _ _ _ he => he⟩

theorem fixed_bounds [Nonempty ι] :
    (∀ l : List (Grid (Phase ι)),
      (Fixed integerEnergy id (model ι) l ∨ Fixed singleRank id (model ι) l) →
        budget ι + 1 ≤ l.length) ∧
    (∃ l : List (Grid (Phase ι)), l.length = budget ι + Fintype.card ι ∧
      Fixed integerEnergy id (model ι) l ∧ Fixed singleRank id (model ι) l) := by
  refine ⟨?_,Quadratic.longer ι,Quadratic.longer_length,Quadratic.longer_fixed,Quadratic.longer_cuts⟩
  rintro l (h|h)
  · exact (energy_optimal _).mp h.solves
  · exact (single_optimal _).mp h.solves

end SymplecticTomography
