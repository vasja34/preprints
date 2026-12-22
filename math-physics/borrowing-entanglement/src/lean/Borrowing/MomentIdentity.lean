module

public import Borrowing.Information
public import Borrowing.Equality

@[expose] public section

/-! Elementary finite interpolation on the union of the two information supports. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m : ℕ}

theorem finite_interpolation {I : Type*} [Fintype I] (S : Finset ℝ)
    (u v a b : I → ℝ) (g : ℝ → ℝ)
    (hu : ∀ i, u i ≠ 0 → a i ∈ S) (hv : ∀ i, v i ≠ 0 → b i ∈ S)
    (h : ∀ j : ℕ, j < S.card → ∑ i, u i * a i^j = ∑ i, v i * b i^j) :
    ∑ i, u i*g (a i) = ∑ i, v i*g (b i) := by
  classical
  induction S using Finset.induction_on generalizing u v g with
  | empty =>
    have hz : ∀ i, u i = 0 := fun i => by_contra fun hn => notMem_empty _ (hu i hn)
    have hw : ∀ i, v i = 0 := fun i => by_contra fun hn => notMem_empty _ (hv i hn)
    simp only [hz,hw,zero_mul,sum_const_zero]
  | insert x S hx ih =>
    rw [card_insert_of_notMem hx] at h
    have h0 := h 0 (by omega)
    simp only [pow_zero,mul_one] at h0
    let f := fun y => (g y-g x)/(y-x)
    have hf : ∀ y, (y-x)*f y = g y-g x := by
      intro y
      by_cases he : y=x
      · simp [he]
      · exact mul_div_cancel₀ _ (sub_ne_zero.mpr he)
    have hm : ∀ (w c : I → ℝ), (∀ i, w i ≠ 0 → c i ∈ insert x S) →
        ∀ i, w i*(c i-x) ≠ 0 → c i ∈ S := by
      intro w c hw i hi
      have ht := (mul_ne_zero_iff.mp hi)
      exact (mem_insert.mp (hw i ht.1)).resolve_left (sub_ne_zero.mp ht.2)
    have hd : ∀ j : ℕ, j < S.card →
        ∑ i, u i*(a i-x)*a i^j = ∑ i, v i*(b i-x)*b i^j := by
      intro j hj
      have he : ∀ w y : ℝ, w*(y-x)*y^j = w*y^(j+1)-x*(w*y^j) := by
        intros
        rw [pow_succ]
        ring
      simp only [he,sum_sub_distrib,← mul_sum,h (j+1) (by omega),h j (by omega)]
    have hs := ih _ _ f (hm u a hu) (hm v b hv) hd
    simp only [mul_assoc,hf] at hs
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h0] at hs
    exact sub_left_inj.mp hs

theorem information_identity {r p : Spectrum m} (h : agrees (2*m) r p) :
    sorted r = sorted p := by
  apply ordered_ext (Tuple.antitone_sortDesc r) (Tuple.antitone_sortDesc p)
  intro f
  change ∑ i, f (sorted r i) = ∑ i, f (sorted p i)
  rw [sum_sorted r f,sum_sorted p f]
  let u := fun i => -log (r i)
  let v := fun i => -log (p i)
  let S := univ.image u ∪ univ.image v
  have hs : S.card ≤ 2*m := by
    apply (card_union_le _ _).trans
    have hu := card_image_le (s:=univ) (f:=u)
    have hv := card_image_le (s:=univ) (f:=v)
    rw [card_univ,Fintype.card_fin] at hu hv
    omega
  let g := fun t => (f (exp (-t))-f 0)/exp (-t)
  have hg : ∀ x : ℝ, 0 ≤ x → x*g (-log x) = f x-f 0 := by
    intro x hx
    rcases hx.eq_or_lt with hx|hx
    · simp [← hx]
    · dsimp only [g]
      rw [neg_neg,exp_log hx,mul_div_cancel₀ _ hx.ne']
  have he := finite_interpolation S r p u v g
    (fun i _ => mem_union_left _ (mem_image_of_mem u (mem_univ i)))
    (fun i _ => mem_union_right _ (mem_image_of_mem v (mem_univ i)))
    (fun j hj => h j (hj.trans_le hs))
  simp only [u,v,hg _ (r.nonneg _),hg _ (p.nonneg _),sum_sub_distrib] at he
  exact sub_left_inj.mp he

theorem first_mismatch {r p : Spectrum m} (h : sorted r ≠ sorted p) :
    ∃ k : ℕ, 0 < k ∧ k < 2*m ∧ agrees k r p ∧ moment p k ≠ moment r k := by
  have he : ∃ k, k < 2*m ∧ moment p k ≠ moment r k := by
    by_contra! ha
    exact h (information_identity fun j hj => (ha j hj).symm)
  let k := Nat.find he
  obtain ⟨hk,hk'⟩ : k < 2*m ∧ moment p k ≠ moment r k := Nat.find_spec he
  have hp : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,moment_zero,moment_zero] at hk'
    exact hk' rfl
  exact ⟨k,hp,hk,fun j hj => by
    by_contra hn
    exact (Nat.find_min he hj) ⟨hj.trans hk,Ne.symm hn⟩,hk'⟩

end Borrowing
