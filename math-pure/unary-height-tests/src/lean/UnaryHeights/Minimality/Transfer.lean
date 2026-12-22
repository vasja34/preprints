module

public import UnaryHeights.Minimality.Tensor

@[expose] public section

noncomputable section
namespace MinimalSystems.Products
open RankComparison.Cycle Function
open scoped Classical
variable {X Y Z : Type} {f : X → X} {x : X} {g : Y → Y} {y : Y} {k : Z → Z} {z : Z}
variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L] [CharP L p]
variable [Fintype (Orbit f x)] (h : Arrow f x g y)
variable (d : 0 < period f x) (e : 0 < period g y)

def sumOver (u : R f x p L) (b : Orbit g y) :=
  ∑ a : Orbit f x, if h.val a = b then eval f x p L a u else 0

include d e in
theorem sum_step (u : R f x p L) (b : Orbit g y) :
    sumOver p L h u (next g y b) = (sumOver p L h u b)^p := by
  unfold sumOver
  rw [sum_pow_char]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective _ (rotation f x d)) _ _ fun a => ?_
  simp only [Equiv.ofBijective_apply,h.property,(rotation g y e).1.eq_iff,eval_step]
  split
  · rfl
  · exact zero_pow (Fact.out : Nat.Prime p).ne_zero

def push (d : 0 < period f x) (e : 0 < period g y) :
    R f x p L →ₗ[ZMod p] R g y p L where
  toFun u := ⟨sumOver p L h u,sum_step p L h d e u⟩
  map_add' u v := by
    apply Subtype.ext
    funext b
    change sumOver p L h (u+v) b = sumOver p L h u b + sumOver p L h v b
    unfold sumOver
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add]
    split <;> simp
  map_smul' c u := by
    apply Subtype.ext
    funext b
    change sumOver p L h (c • u) b = c • sumOver p L h u b
    unfold sumOver
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    split <;> simp

theorem push_value (u : R f x p L) (b : Orbit g y) :
    eval g y p L b (push p L h d e u) = sumOver p L h u b := rfl

include d e in
theorem projection (u : R f x p L) (v : R g y p L) :
    push p L h d e (u * pull p L h v) = push p L h d e u * v := by
  apply Subtype.ext
  funext b
  change eval g y p L b (push p L h d e (u * pull p L h v)) = eval g y p L b (push p L h d e u * v)
  rw [map_mul (eval g y p L b),push_value,push_value]
  unfold sumOver
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul,natural]
  split
  · rename_i r
    rw [r]
  · rw [zero_mul]

include d in
theorem push_id :
    push p L (⟨fun a => a,fun _ => rfl⟩ : Arrow f x f x) d d = LinearMap.id := by
  ext u b
  change (∑ a, if a = b then eval f x p L a u else 0) = eval f x p L b u
  simp

include d e in
theorem transitive [Fintype (Orbit g y)] (j : Arrow g y k z) (c : 0 < period k z) :
    push p L (⟨j.val ∘ h.val,fun a => (congrArg j.val (h.property a)).trans (j.property _)⟩ :
      Arrow f x k z) d c = (push p L j e c).comp (push p L h d e) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext t
  change (∑ a, if j.val (h.val a) = t then eval f x p L a u else 0) =
    ∑ b, if j.val b = t then sumOver p L h u b else 0
  simp only [sumOver,Finset.ite_sum_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Orbit g y)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (h.val a)]
  · simp
  · intro b _ n
    simp [Ne.symm n]
  · simp

end MinimalSystems.Products
