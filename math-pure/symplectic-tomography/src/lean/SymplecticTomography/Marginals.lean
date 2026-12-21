import SymplecticTomography.FirstLayer

/-! What the complete collection of marginal ranks fails to determine. -/
noncomputable section
open ArithmeticProofFramework
namespace SymplecticTomography.Shtuka
open Quadrant

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    {ι : Type} [Fintype ι] [LinearOrder ι] {z w : Columns A ι}

theorem read_pair (hz : z ∈ inputs A ι) (r : Request (Phase ι)) :
    thresholds A p r z = query r (target A z) := by
  obtain ⟨T,rfl⟩ := hz
  rw [threshold_frame, target_hide]

theorem fixed_pairs :
    Fixed (thresholds A p) (target A) (inputs A ι) ((Mixed.design ι).map encode) ∧
    ((Mixed.design ι).map encode).length = budget ι := by
  refine ⟨?_, by rw [List.length_map, Mixed.design_length]⟩
  intro z hz w hw he
  have mem {v} (hv : v ∈ inputs A ι) : target A v ∈ model ι := by
    rw [← image A]
    exact Set.mem_image_of_mem _ hv
  exact Quadrant.fixed _ (mem hz) _ (mem hw) fun r hr =>
    (read_pair A p hz r).symm.trans ((he r hr).trans (read_pair A p hw r))

/-- A repeated label and level give a single cut even at a degenerate level. -/
theorem marginal (hz : z ∈ inputs A ι) (i : Phase ι) (t : ℝ) :
    layer A p ((z i).step t) =
      joint (axis i) (axis i) t t (target A z) := by
  have h := read_pair A p hz ⟨axis i,axis i,t,t⟩
  simpa only [thresholds, query, build_axis A hz, inf_idem] using h

theorem all_marginals (hz : z ∈ inputs A ι) (hw : w ∈ inputs A ι) :
    (∀ (q : Nat.Primes) (i : Phase ι) (t : ℝ),
      layer A q ((z i).step t) = layer A q ((w i).step t)) ↔
    ∀ i, target A z i i = target A w i i := by
  constructor
  · intro he i
    have mem {v} (hv : v ∈ inputs A ι) : target A v ∈ model ι := by
      rw [← image A]
      exact Set.mem_image_of_mem _ hv
    have u := evaluate A (⟨2,Nat.prime_two⟩ : Nat.Primes) (.cut (axis i)) hz
    have v := evaluate A (⟨2,Nat.prime_two⟩ : Nat.Primes) (.cut (axis i)) hw
    simp only [Shtuka.observe,build_axis A hz,readRank] at u
    simp only [Shtuka.observe,build_axis A hw,readRank] at v
    have e := (tail_inj (pair_nonneg (mem hz).1 (axis i))
      (pair_nonneg (mem hw).1 (axis i))).mp (u.symm.trans ((he _ i 1).trans v))
    simpa only [pair_axis] using e
  · intro he q i t
    rw [marginal A q hz, marginal A q hw]
    simp only [joint, across, Quadrant.along, lengthOf, energy_axis, pair_axis, he i]

open Plane in
theorem unseen :
    ∃ z ∈ inputs A I, ∃ w ∈ inputs A I,
      target A z = sample 1 ∧ target A w = sample (-1) ∧ target A z ≠ target A w ∧
      (∀ (q : Nat.Primes) (i : Phase I) (t : ℝ),
        layer A q ((z i).step t) = layer A q ((w i).step t)) ∧
      ∀ q : Nat.Primes,
        layer A q ((z x).step 0 ⊓ (z y).step 0) = 3/8 ∧
        layer A q ((w x).step 0 ⊓ (w y).step 0) = 1/8 ∧
        layer A q ((z x).step 0) * layer A q ((z y).step 0) = 1/4 ∧
        layer A q ((w x).step 0) * layer A q ((w y).step 0) = 1/4 := by
  obtain ⟨z,hz,w,hw,ez,ew,hn,h⟩ := two_tips A
  refine ⟨z,hz,w,hw,ez,ew,hn,(all_marginals A hz hw).mpr ?_, fun q => ?_⟩
  · rintro (i|i)
    · rw [Subsingleton.elim i 0, ez, ew, first, first]
    · rw [Subsingleton.elim i 0, ez, ew, second, second]
      norm_num
  · refine ⟨(h q).2.2.1,(h q).2.2.2,?_⟩
    rw [zero_cut A q hz,zero_cut A q hz,zero_cut A q hw,zero_cut A q hw]
    norm_num

end SymplecticTomography.Shtuka
