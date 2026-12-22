module

public import CubicLifts.Response

/-! Full column rank, including repeated directions and empty index sets.
The kernel obstruction needs no regularity of contacts. -/

@[expose] public section
namespace CubicLifts.Family
open Finset Polynomial
variable {p k : ℕ} [Fact p.Prime] {ι J : Type} [Fintype ι]

theorem top {z : Level p k} (h : (p : Level p k)*z = 0) : ∃ a, z = digit p k a := by
  apply ExistsUnique.exists
  apply residual_digit
  rw [← ZMod.natCast_zmod_val z] at h ⊢
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,mul_comm p] at h
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_right (Fact.out : Nat.Prime p).pos
    ((dvd_of_eq (pow_succ p (k+1)).symm).trans h)

theorem last_sum (v : ι → ZMod p) (w : ι → Level p k) :
    (∑ i, digit p k (v i)*w i) = 0 ↔ ∑ i, v i*reduce p k (w i) = 0 := by
  simp only [digit,mul_assoc,← Finset.mul_sum]
  rw [← mul_zero (stride p k),stride_cancel]
  simp

abbrev Fibre (k : ℕ) (α : ι → ZMod p) := {u : ι → Level p k // reduce p k ∘ u = α}

variable (f : (Level p k)[X]) (h : ι → (Level p k)[X]) (m : J → Level p k) (α : ι → ZMod p)

noncomputable def base := model (f.map (reduce p k)) (fun i => (h i).map (reduce p k)) α

def Kernel (v : ι → ZMod p) : Prop :=
  ∀ j a b, critical (base f h α) (reduce p k (m j)) a b →
    ∑ i, v i*((h i).map (reduce p k)).eval a = 0

def Full : Prop := ∀ v, Kernel f h m α v → v = 0

def Regular : Prop := ∀ j, Good (base f h α) (reduce p k (m j))

noncomputable def observe (u : Fibre k α) (j : J) := response (model f h u.val) (m j)

theorem reduction (u : Fibre k α) : (model f h u.val).map (reduce p k) = base f h α := by
  rw [model_map,u.property,base]

def perturb (u : Fibre k α) (v : ι → ZMod p) : Fibre k α :=
  ⟨fun i => u.val i + digit p k (v i),by
    funext i
    simpa using (show reduce p k (u.val i) = α i from congrFun u.property i)⟩

omit [Fintype ι] in
theorem perturb_ne (u : Fibre k α) {v : ι → ZMod p} (hv : v ≠ 0) :
    perturb α u v ≠ u := by
  intro e
  apply hv
  funext i
  have he : u.val i + digit p k (v i) = u.val i := congrFun (congrArg Subtype.val e) i
  apply digit_injective p k
  rw [Pi.zero_apply,digit_zero]
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem invisible (u : Fibre k α) {v : ι → ZMod p} (hv : Kernel f h m α v) (j : J) :
    counts (model f h (perturb α u v).val) (m j) = counts (model f h u.val) (m j) := by
  funext t
  rw [split (reduce p k),split (reduce p k)]
  apply sum_congr rfl
  intro a _
  by_cases hc : critical (base f h α) (reduce p k (m j)) a (reduce p k t)
  · unfold localCount
    congr 1
    ext x
    by_cases hx : reduce p k x = a
    · have eq := vary f h (perturb α u v).val u.val (m j) t x
      have e : ∑ i, ((perturb α u v).val i - u.val i)*(h i).eval x = 0 := by
        simp only [perturb,add_sub_cancel_left]
        rw [last_sum]
        simp only [at_residue (reduce p k) _ hx]
        exact hv _ _ _ hc
      rw [mem_filter,mem_filter,sub_eq_zero.mp (eq.trans e)]
    · simp [hx]
  · apply off (level_map p k)
    · rw [line_map,line_map,reduction,reduction]
    · rw [line_map,reduction];exact hc

theorem necessary (hi : Function.Injective (observe f h m α)) : Full f h m α := by
  intro v hv
  by_contra hn
  let u : Fibre k α := ⟨fun i => ↑(α i).val,by funext i;simp⟩
  apply perturb_ne α u hn
  apply hi
  funext j
  simp only [observe,response,invisible f h m α u hv j]

/-- Every critical evaluation row has a lift (up to nonzero scaling)
annihilating the difference of the two candidate parameters. -/
def Relations (z : ι → Level p k) : Prop :=
  ∀ j a b, critical (base f h α) (reduce p k (m j)) a b →
    ∃ (w : ι → Level p k) (c : ZMod p), c ≠ 0 ∧
      (∀ i, reduce p k (w i) = c*((h i).map (reduce p k)).eval a) ∧ ∑ i, z i*w i = 0

theorem rows (hp : (2:ZMod p) ≠ 0) (hg : Regular f h m α) (u v : Fibre k α)
    (he : observe f h m α u = observe f h m α v) : Relations f h m α (u.val - v.val) := by
  intro j a b ha
  have aux (w : Fibre k α) := lift (level_map p k) (f := model f h w.val)
    (m := m j) (a := a) (b := b) (by rw [reduction];exact hg j) (by rw [reduction];exact ha)
  obtain ⟨⟨x,t⟩,⟨hx,ht⟩,hu⟩ := (aux u).exists
  obtain ⟨⟨y,s⟩,⟨hy,hs⟩,hv⟩ := (aux v).exists
  have e : t = s := height_eq hp (by rw [reduction];exact hg j) (by rw [reduction];exact ha)
    (by rw [reduction,reduction]) hx ht hu hy hs hv (congrFun he j)
  subst s
  exact row (by rw [reduction];exact hg j) (by rw [reduction];exact ha) hx hy ht hu hv

theorem cancel (hf : Full f h m α) (z : ι → Level p k) (hz : Relations f h m α z)
    (hn : ∀ i, (p : Level p k)*z i = 0) : z = 0 := by
  choose v hv using fun i => top (hn i)
  have he : v = 0 := by
    apply hf
    intro j a b ha
    obtain ⟨w,c,hc,hw,he⟩ := hz j a b ha
    simp only [hv] at he
    rw [last_sum] at he
    apply mul_left_cancel₀ hc
    rw [mul_zero,Finset.mul_sum]
    simp only [hw,← mul_left_comm c (v _) _] at he
    exact he
  funext i
  rw [hv,he,Pi.zero_apply,digit_zero,Pi.zero_apply]

theorem trivial (hf : Full f h m α) (z : ι → Level p k) (hz : Relations f h m α z) : z = 0 := by
  suffices h : ∀ n : ℕ, (∀ i, (p : Level p k)^n*z i = 0) → z = 0 by
    exact h (k+2) (by intro i;rw [← Nat.cast_pow,CharP.cast_eq_zero,zero_mul])
  intro n hn
  induction n with
  | zero => funext i;simpa using hn i
  | succ n ih =>
    apply ih
    have h := cancel f h m α hf (fun i => (p : Level p k)^n*z i) (by
      intro j a b ha
      obtain ⟨w,c,hc,hw,he⟩ := hz j a b ha
      exact ⟨w,c,hc,hw,by simp only [mul_assoc,← Finset.mul_sum,he,mul_zero]⟩)
      (by intro i;rw [← mul_assoc,← pow_succ',hn])
    exact fun i => congrFun h i

theorem rank_iff (hp : (2:ZMod p) ≠ 0) (hg : Regular f h m α) :
    Function.Injective (observe f h m α) ↔ Full f h m α := by
  refine ⟨necessary f h m α,fun hf u v e => ?_⟩
  exact Subtype.ext (sub_eq_zero.mp (trivial f h m α hf _ (rows f h m α hp hg u v e)))

end CubicLifts.Family
