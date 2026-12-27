import NoisyTomography.Squeeze

/-! A single infinite rational reply list defeats every finite selection, even at equality. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {α : Type} [Countable α] {f ε : ℝ}

theorem skip_scales (A : α → Arrow) (f : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, s ≠ exceptionH f (A i) ∧ s ≠ exceptionV f (A i) := by
  let S := range (fun i => exceptionH f (A i)) ∪ range (fun i => exceptionV f (A i))
  have c : Set.Countable S := (countable_range _).union (countable_range _)
  have b : ¬(univ : Set ℝ) ⊆ log '' S := fun sub =>
    Set.not_countable_univ ((c.image Real.log).mono sub)
  obtain ⟨z,_,hz⟩ := Set.not_subset.mp b
  have no : exp z ∉ S := fun he => hz ⟨_,he,Real.log_exp _⟩
  exact ⟨exp z, Real.exp_pos z, fun i =>
    ⟨fun e => no (Or.inl ⟨i,e.symm⟩),fun e => no (Or.inr ⟨i,e.symm⟩)⟩⟩

theorem rational_middle {a b : ℝ} (h : |a-b| < 2*ε) :
    ∃ q : ℚ, |(q:ℝ)-a| < ε ∧ |(q:ℝ)-b| < ε := by
  obtain ⟨l,r⟩ := abs_lt.mp h
  have p := abs_nonneg (a-b)
  obtain ⟨q,hq,kq⟩ := exists_rat_btwn
    (show max (a-ε) (b-ε) < min (a+ε) (b+ε) by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]; constructor <;> constructor <;> linarith)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hq
  obtain ⟨h3,h4⟩ := lt_min_iff.mp kq
  refine ⟨q,?_⟩
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem finite_obstruction (hf : 1 < f) (he : contrast f ≤ 2*ε) (A : α → Arrow) :
    ∃ s : ℝ, 0 < s ∧ ∃ replies : α → ℚ,
      (∀ i, |(replies i:ℝ) - reading s (A i)| < ε) ∧
      ∀ J : Finset α, ∃ u : ℝ, f^2*s < u ∧ ∀ i ∈ J, |(replies i:ℝ) - reading u (A i)| < ε := by
  obtain ⟨s,hs,avoid⟩ := skip_scales A f
  have h (i : α) := rational_middle ((avoid_pair hf hs (avoid i).1 (avoid i).2).trans_le he)
  choose r hr using h
  refine ⟨s,hs,r,fun i => (hr i).2,fun J => ?_⟩
  have hp : 0 < f^2*s := mul_pos (sq_pos_of_pos (by linarith)) hs
  have e : ∀ᶠ t in 𝓝 (f^2*s), ∀ i ∈ J, |(r i:ℝ) - reading t (A i)| < ε := by
    rw [J.eventually_all]
    intro i _
    have w : ContinuousAt (fun t => |(r i:ℝ) - reading t (A i)|) (f^2*s) :=
      (continuousAt_const.sub (reading_cont hp _)).abs
    exact w.tendsto.eventually_lt_const (hr i).1
  exact e.exists_gt

def Covers (f guess e : ℝ) := e ≤ f * guess ∧ guess ≤ f * e

theorem incompatible (hf : 1 < f) {s u g : ℝ} (hu : f^2*s < u)
    (a : Covers f g s) (b : Covers f g u) : False := by
  have hp : 0 < f := by linarith
  exact hu.not_ge (b.1.trans (by rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left a.2 hp.le))

/-- All possible next questions on rational histories may be submitted at once. -/
theorem adaptive_obstruction (hf : 1 < f) (he : contrast f ≤ 2*ε)
    (ask : List ℚ → Arrow) :
    ∃ s : ℝ, 0 < s ∧ ∃ replies : List ℚ → ℚ,
      (∀ i, |(replies i:ℝ) - reading s (ask i)| < ε) ∧
      ∀ (J : Finset (List ℚ)) (g : ℝ), ∃ t : ℝ, 0 < t ∧
        (∀ i ∈ J, |(replies i:ℝ) - reading t (ask i)| < ε) ∧ ¬Covers f g t := by
  obtain ⟨s,hs,r,a,b⟩ := finite_obstruction hf he ask
  refine ⟨s,hs,r,a,fun J g => ?_⟩
  by_cases ok : Covers f g s
  · obtain ⟨u,hu,h⟩ := b J
    have hp : 0 < f := by linarith
    exact ⟨u, (show 0 < f^2*s by positivity).trans hu,h,incompatible hf hu ok⟩
  exact ⟨s,hs,fun i _ => a i,ok⟩

end NoisyTomography
