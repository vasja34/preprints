module

public import Borrowing.MomentChart

@[expose] public section

/-! A first differing moment of order k needs precisely k+1 slots. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {k m : ℕ}

theorem positive_neighborhood {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    {y : Fin m → ℝ | ∀ i, 0 < y i} ∈ 𝓝 x := by
  apply eventually_all.mpr
  intro i
  exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx i))

theorem vary_moment (hk : 0 < k) (r : Spectrum (k+1)) (hr : ∀ i, 0 < r i)
    (hi : Function.Injective r) {U : Set (Fin (k+1) → ℝ)} (hU : U ∈ 𝓝 (r:Fin (k+1) → ℝ)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ p : Spectrum (k+1), (p:Fin (k+1) → ℝ) ∈ U ∧
      (∀ i, 0 < p i) ∧ agrees k r p ∧ moment p k = moment r k + t := by
  let y := fun t : ℝ => fun i : Fin (k+1) =>
    if i.val = k then moment r k + t else moment r i
  have hy : Continuous y := by
    apply continuous_pi
    intro i
    by_cases he : i.val = k
    · simp only [y,ite_eq_left he]; exact continuous_const.add continuous_id
    simp only [y,ite_eq_right he]; exact continuous_const
  have h0 : y 0 = momentMap r := by
    funext i
    unfold y momentMap
    split
    · rename_i h
      rw [h,add_zero]
      rfl
    rfl
  have ht := hy.tendsto 0
  rw [h0] at ht
  have hn := image_mem_map (m:=momentMap) (inter_mem hU (positive_neighborhood hr))
  rw [moment_local hr hi] at hn
  filter_upwards [ht hn] with t h
  obtain ⟨x,⟨hx,hp⟩,he⟩ := h
  have hu : ∑ i, x i = 1 := by
    have hz := congrFun he ⟨0,by omega⟩
    simp only [y,momentMap,atomMoment,pow_zero,mul_one,ite_eq_right hk.ne,
      moment_zero] at hz
    exact hz
  let p : Spectrum (k+1) := ⟨x,fun i => (hp i).le,hu⟩
  refine ⟨p,hx,hp,?_,?_⟩
  · intro j hj
    have hv := congrFun he ⟨j,by omega⟩
    simp only [y,ite_eq_right hj.ne] at hv
    exact hv.symm
  have hv := congrFun he ⟨k,by omega⟩
  simpa only [y,ite_true] using (show moment p k = y t ⟨k,by omega⟩ from hv)

theorem simple_example (m : ℕ) [NeZero m] :
    ∃ r : Spectrum m, (∀ i, 0 < r i) ∧ Function.Injective r := by
  let S := ∑ i : Fin m, ((i.val:ℝ)+1)
  have hs : 0 < S := sum_pos (fun _ _ => by positivity) univ_nonempty
  let x := fun i : Fin m => ((i.val:ℝ)+1)/S
  have hx : ∀ i, 0 < x i := fun i => div_pos (by positivity) hs
  have hu : ∑ i, x i = 1 := by
    simp only [x,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hs.ne'
  refine ⟨⟨x,fun i => (hx i).le,hu⟩,hx,?_⟩
  change Function.Injective x
  intro i j h
  have he := (div_left_inj₀ hs.ne').mp h
  exact Fin.ext (by exact_mod_cast add_right_cancel he)

theorem minimal_examples (hk : 0 < k) :
    ∃ r p : Spectrum (k+1), (∀ i, 0 < r i) ∧ (∀ i, 0 < p i) ∧
    agrees k r p ∧ moment p k ≠ moment r k := by
  obtain ⟨r,hr,hi⟩ := simple_example (k+1)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (vary_moment hk r hr hi univ_mem)
  obtain ⟨p,_,hp,hc,he⟩ := h (y:=ε/2) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  exact ⟨r,p,hr,hp,hc,by linarith only [he,hε]⟩

theorem slots_necessary {r p : Spectrum m} (h : agrees k r p)
    (hd : moment p k ≠ moment r k) : k+1 ≤ m := by
  by_contra! ht
  have he := short_identity (r:=r) (p:=p) (fun j hj => h j (by omega))
  have hh := sum_sorted r (atomMoment k)
  rw [he,sum_sorted] at hh
  exact hd hh

end Borrowing
