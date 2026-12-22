module

public import CubicLifts.Pencil
public import CubicLifts.Update

/-! From equality of exact responses to equality of individual critical
heights in a polynomial pencil. -/
@[expose] public section
namespace CubicLifts.Family
open Finset Polynomial
variable {p k : ℕ} [Fact p.Prime]

noncomputable def response (f : (Level p k)[X]) (m : Level p k) :=
  amplitude (fun t => (counts f m t : ℤ))

theorem height_eq (hp : (2:ZMod p) ≠ 0)
    {f g : (Level p k)[X]} {m x y t s : Level p k} {a b : ZMod p}
    (hg : Good (f.map (reduce p k)) (reduce p k m))
    (ha : critical (f.map (reduce p k)) (reduce p k m) a b)
    (hm : g.map (reduce p k) = f.map (reduce p k))
    (hx : reduce p k x = a) (ht : reduce p k t = b) (hf : critical f m x t)
    (hy : reduce p k y = a) (hs : reduce p k s = b) (hf' : critical g m y s)
    (he : response f m = response g m) : t = s := by
  have hr := level_map p k
  obtain ⟨u,hu⟩ := parity hr hp hg ha hx ht hf
  obtain ⟨v,hv⟩ := parity hr hp (f := g) (m := m) (by rw [hm]; exact hg)
    (by rw [hm];exact ha) hy hs hf'
  let n (z : Level p k) : ℤ := counts f m z - (counts g m z : ℤ)
  have hz : amplitude n = 0 :=
    (amplitude_sub (fun w => (counts f m w : ℤ)) (fun w => (counts g m w : ℤ))).trans
      (sub_eq_zero.mpr he)
  have hh (w : Level p k) (h : n w = n t) (hw : reduce p k w = b)
      (hn : t ≠ w) (hn' : s ≠ w) : t = s := by
    have h' := congrArg (fun z : ℤ => (z : ZMod 2)) h
    simp only [n,Int.cast_sub,Int.cast_natCast] at h'
    by_contra hne
    rw [hu _ hw,hv _ hw,hu _ ht,hv _ ht,ite_eq_right hn,ite_eq_right hn',
      ite_eq_left rfl,ite_eq_right (Ne.symm hne)] at h'
    simp at h'
  have e := stride_ne p k
  by_cases h : s = t + stride p k
  · refine hh (t-stride p k) (by simpa using (zero_shift _ hz (t-stride p k)).symm)
      (by simp [ht]) (by intro h';apply e;linear_combination h') ?_
    intro h'
    apply e
    apply (hr.unit (a := 2) (by rw [map_ofNat];exact hp)).mul_left_cancel
    linear_combination h' - h
  · exact hh _ (zero_shift _ hz t) (by simp [ht]) (by simp [e]) h

variable {ι : Type} [Fintype ι] {R K : Type} [CommRing R] [Field K]

noncomputable def model (f : R[X]) (h : ι → R[X]) (u : ι → R) := f + ∑ i, C (u i)*h i

theorem model_map (ρ : R →+* K) (f : R[X]) (h : ι → R[X]) (u : ι → R) :
    (model f h u).map ρ = model (f.map ρ) (fun i => (h i).map ρ) (ρ ∘ u) := by
  simp [model,Polynomial.map_sum]

theorem vary (f : R[X]) (h : ι → R[X]) (u v : ι → R) (m t y : R) :
    (line (model f h u) m t).eval y - (line (model f h v) m t).eval y =
      ∑ i, (u i-v i)*(h i).eval y := by
  simp only [line_eval,model,eval_add,eval_finsetSum,eval_mul,eval_C,sub_mul,sum_sub_distrib]
  ring

theorem vary_prime (f : R[X]) (h : ι → R[X]) (u v : ι → R) (m t y : R) :
    (derivative (line (model f h u) m t)).eval y -
    (derivative (line (model f h v) m t)).eval y =
      ∑ i, (u i-v i)*(derivative (h i)).eval y := by
  simp only [line_prime,model,derivative_add,derivative_sum,derivative_C_mul,
    eval_add,eval_finsetSum,eval_mul,eval_C,sub_mul,sum_sub_distrib]
  ring

/-- A row equation in R whose reduction is a nonzero multiple of the
evaluation row. The two lifts being compared need not be adjacent. -/
theorem row {ρ : R →+* K} {f : R[X]} {h : ι → R[X]} {u v : ι → R} {m x y t : R} {a b : K}
    (hg : Good ((model f h u).map ρ) (ρ m))
    (ha : critical ((model f h u).map ρ) (ρ m) a b)
    (hx : ρ x = a) (hy : ρ y = a) (ht : ρ t = b)
    (hu : critical (model f h u) m x t) (hv : critical (model f h v) m y t) :
    ∃ (w : ι → R) (c : K), c ≠ 0 ∧ (∀ i, ρ (w i) = c*((h i).map ρ).eval a) ∧
      ∑ i, (u i - v i)*w i = 0 := by
  obtain ⟨d,ed,hd⟩ := difference (line (model f h u) m t) hx hy
  obtain ⟨r,er,hr⟩ := difference (derivative (line (model f h u) m t)) hx hy
  rw [line_map,ht,ha.2] at hd
  rw [← derivative_map,line_map,ht] at hr
  refine ⟨fun i => r*(h i).eval y - d*(derivative (h i)).eval y,ρ r,
    by rw [hr];exact hg.second _ _ ha,fun i => ?_,?_⟩
  · rw [map_sub,map_mul,map_mul,hd,zero_mul,sub_zero,at_residue ρ _ hy]
  · simp only [mul_sub,← mul_left_comm r (u _ - v _) _,← mul_left_comm d (u _ - v _) _,
      sum_sub_distrib,← Finset.mul_sum]
    rw [← vary f h u v m t y,← vary_prime f h u v m t y, hv.1,hv.2]
    rw [hu.1] at ed
    rw [hu.2] at er
    linear_combination d*er - r*ed

end CubicLifts.Family
