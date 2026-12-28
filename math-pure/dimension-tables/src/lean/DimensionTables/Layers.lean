module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace DimensionTables

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [Lattice L] [RealValuedLattice L]

theorem inf_incidence (U W A : L) :
    val (U ⊓ A) + val (W ⊓ A) ≤ val ((U ⊔ W) ⊓ A) + val ((U ⊓ W) ⊓ A) := by
  have h : (U ⊓ A) ⊔ (W ⊓ A) ≤ (U ⊔ W) ⊓ A :=
    sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
  have m := val_sup_add_val_inf (U ⊓ A) (W ⊓ A)
  rw [show U ⊓ A ⊓ (W ⊓ A) = U ⊓ W ⊓ A from by
    simp [inf_comm,inf_left_comm]] at m
  linarith [strict.monotone h]

variable {ι : Type*} [Fintype ι]

def incidence (p : ι → ℝ) (A : ι → L) (U : L) := ∑ i, p i * val (A i ⊓ U)

theorem incidence_super {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (A : ι → L) (X Y : L) :
    incidence p A X + incidence p A Y ≤
    incidence p A (X ⊔ Y) + incidence p A (X ⊓ Y) := by
  unfold incidence
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  simpa only [inf_comm (A i)] using inf_incidence X Y (A i)

def optimum (f : L → ℝ) (s : ℝ) (a : L) :=
  ∀ U, f U - s*val U ≤ f a - s*val a

theorem order_of_prices {f : L → ℝ} {s t : ℝ} {a b : L}
    (super : ∀ U V, f U + f V ≤ f (U ⊔ V) + f (U ⊓ V))
    (hs : optimum f s a) (ht : optimum f t b) (st : s < t) : b ≤ a := by
  by_contra hn
  have hlt : val (a ⊓ b) < val b := strict (lt_of_le_of_ne inf_le_right
    (fun h => hn (by rw [←h]; exact inf_le_left)))
  nlinarith [hs (a ⊔ b),ht (a ⊓ b),super a b,
    mul_pos (sub_pos.mpr st) (sub_pos.mpr hlt),
    congrArg (fun x : ℝ => s*x) (val_sup_add_val_inf a b)]

/-- Projection onto the interval [a,b]. -/
def layer (a b X : L) := a ⊔ (X ⊓ b)

theorem layer_value {a b : L} (ab : a ≤ b) (X : L) :
    val (layer a b X) - val a = val (X ⊓ b) - val (X ⊓ a) := by
  have h := val_sup_add_val_inf a (X ⊓ b)
  rw [show a ⊓ (X ⊓ b) = X ⊓ a by
    rw [inf_left_comm,inf_eq_left.mpr ab]] at h
  unfold layer
  linarith

theorem layer_meet {a b U : L} (au : a ≤ U) (ub : U ≤ b) (X : L) :
    val (layer a b X ⊓ U) - val a = val (X ⊓ U) - val (X ⊓ a) := by
  have h := val_sup_add_val_inf (layer a b X) U
  have e : layer a b X ⊔ U = U ⊔ X ⊓ b := by
    unfold layer
    rw [sup_comm _ U,←sup_assoc,sup_eq_left.mpr au]
  rw [e] at h
  have q := val_sup_add_val_inf U (X ⊓ b)
  rw [inf_left_comm, inf_eq_left.mpr ub] at q
  linarith [layer_value (au.trans ub) X]

omit [RealValuedLattice L] in
theorem layer_increasing (a b : L) : Monotone (layer a b) :=
  fun _ _ h => sup_le_sup_left (inf_le_inf_right b h) a

omit [RealValuedLattice L] in
theorem layer_order (a b X Y : L) :
    layer a b X ⊔ layer a b Y ≤ layer a b (X ⊔ Y) ∧
    layer a b (X ⊓ Y) ≤ layer a b X ⊓ layer a b Y :=
  ⟨sup_le (layer_increasing a b le_sup_left) (layer_increasing a b le_sup_right),
    le_inf (layer_increasing a b inf_le_left) (layer_increasing a b inf_le_right)⟩

theorem layer_stability {p : ι → ℝ} {A : ι → L} {z : ℝ} {a b : L}
    (opt : optimum (incidence p A) z a) {U : L} (au : a ≤ U) (ub : U ≤ b) :
    ∑ i, p i * (val (layer a b (A i) ⊓ U) - val a) ≤ z * (val U - val a) := by
  have h : (∑ i, p i * (val (layer a b (A i) ⊓ U) - val a)) =
      incidence p A U - incidence p A a := by
    unfold incidence
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [layer_meet au ub,mul_sub])
  rw [h]
  linarith [opt U]

theorem layer_total {p : ι → ℝ} {A : ι → L} {z : ℝ} {a b : L} (ab : a ≤ b)
    (oa : optimum (incidence p A) z a) (ob : optimum (incidence p A) z b) :
    ∑ i, p i * (val (layer a b (A i)) - val a) = z * (val b - val a) := by
  have e : (∑ i, p i * (val (layer a b (A i)) - val a)) =
      incidence p A b - incidence p A a := by
    unfold incidence
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [layer_value ab,mul_sub])
  rw [e]
  linarith [oa b,ob a]

theorem chain_step {f : L → ℝ} {a b : L} (ab : a ≤ b)
    (super : ∀ U V, f U + f V ≤ f (U ⊔ V) + f (U ⊓ V))
    {z : ℝ} (opt : optimum f z a) (W : L) :
    f (W ⊓ b) - f (W ⊓ a) ≤ z * (val (W ⊓ b) - val (W ⊓ a)) := by
  have h := super a (W ⊓ b)
  rw [inf_left_comm,inf_eq_left.mpr ab] at h
  have t := opt (layer a b W)
  change f (W ⊓ b) - f (W ⊓ a) ≤ _
  rw [←layer_value ab]
  unfold layer at *
  linarith

theorem three_inside (U A B C : L) :
    val (A ⊓ U) + val (B ⊓ U) + val (C ⊓ U) ≤ 2*val U + val (A ⊓ B ⊓ C) := by
  linarith [inf_incidence A B U,inf_incidence (A ⊓ B) C U,
    strict.monotone (inf_le_right : (A ⊔ B) ⊓ U ≤ U),
    strict.monotone (inf_le_right : (A ⊓ B ⊔ C) ⊓ U ≤ U),
    strict.monotone (inf_le_left : A ⊓ B ⊓ C ⊓ U ≤ A ⊓ B ⊓ C)]

end DimensionTables
