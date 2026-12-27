-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.PolynomialFlatBound

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (vleft)
variable {Ω P P' : Type} [Fintype Ω] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  {Z W : P → Type} {Z' : P' → Type}

open Classical in
def elimPos (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (z : ∀ p, Z p) : ℚ := ∑ x, if ∀ p, z p = f p x then w x else 0

theorem hq_eq {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

open Classical in
theorem elim_pos_integral_identity [∀ p, Fintype (Z p)] (w : Ω → ℚ) (f : ∀ p, Ω → Z p) (R : ∀ p, W p → Ω → Prop)
    (hR : ∀ p z x x', f p x = f p x' → R p z x → R p z x') {S : (∀ p, W p) → ℚ}
    (hS : ∀ z, S z = ∑ x, if ∀ p, R p (z p) x then w x else 0) : IsRationalTensorRestriction S (elimPos w f) := by
  refine ⟨fun p z b => if ∃ x, f p x = b ∧ R p z x then 1 else 0, fun z => ?_⟩
  simp only [hS, applyTensorMaps, elimPos, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single fun p => f p x]
  · have key : ∀ p, (∃ x', f p x' = f p x ∧ R p (z p) x') ↔ R p (z p) x :=
      fun p => ⟨fun ⟨x', h, h'⟩ => hR p _ x' x h h', fun h => ⟨x, rfl, h⟩⟩
    simp [key, Fintype.prod_boole]
  · intro b _ hb
    rw [ite_eq_right fun h => hb (funext h), mul_zero]
  · simp

omit [DecidableEq P] in
theorem exists_exists_ne_zero_of_sum_ne_zero_ite_eq {w : Ω → ℚ} {f : ∀ p, Ω → Z p} {z : ∀ p, Z p} (h : elimPos w f z ≠ 0) :
    ∃ x, ∀ p, z p = f p x := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, by_contra fun h' => hx (ite_eq_right h')⟩

omit [DecidableEq P] in
theorem elim_pos_ne_zero {w : Ω → ℚ} {f : ∀ p, Ω → Z p} (hw : w ≠ 0) (hf : ∀ x x', (∀ p, f p x = f p x') → x = x') :
    elimPos w f ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => f p x, ?_⟩
  rw [elimPos, sum_eq_single x]
  · simpa using hx
  · exact fun x' _ h => ite_eq_right fun h' => h (hf x x' h').symm
  · simp

theorem polynomial_bound_integral_identity {Q : Type} (F : TensorValuation Q) [Nonempty P] [∀ p, Fintype (Z p)] [∀ p, Fintype (Z' p)] (w : Ω → ℚ)
    (f : ∀ p, Ω → Z p) (f' : ∀ p, Ω → Z' p) (y : P → Q) (y' : P' → Q)
    (h : ∀ p', (∀ x x', f' p' x = f' p' x') ∨ ∃ p, y p = y' p' ∧ ∀ x x', f p x = f p x' → f' p' x = f' p' x') :
    F.val (labelledTensor (elimPos w f') y') ≤ F.val (labelledTensor (elimPos w f) y) := by
  classical
  have h' : ∀ p', ∃ p, (∀ x x', f p x = f p x' → f' p' x = f' p' x') ∧
      ((∀ x x', f' p' x = f' p' x') ∨ y p = y' p') := fun p' => by
    rcases h p' with hc | ⟨p, hp, hr⟩
    exacts [⟨Classical.arbitrary P, fun x x' _ => hc x x', .inl hc⟩, ⟨p, hr, .inr hp⟩]
  choose π flagInProof hOverBound using h'
  have merge : F.val (labelledTensor (elimPos w f') (y ∘ π)) ≤ F.val (labelledTensor (elimPos w f) y) := by
    rw [← F.push']
    refine F.finrank_bound (elim_pos_integral_identity w f (fun p (z : ∀ p', Z' p') x => ∀ p', π p' = p → z p' = f' p' x) ?_ fun z => ?_) y
    · rintro p z x x' hx hz p' rfl
      exact (hz p' rfl).trans (flagInProof p' x x' hx)
    · refine sum_congr rfl fun x _ => hq_eq ⟨?_, fun hz p' => hz _ p' rfl⟩
      rintro hz p p' rfl
      exact hz p'
  have move := F.log_bound_label_space_geometry (elimPos w f') (y ∘ π) y' (fun p' => univ.image (f' p')) fun z hz p' => by
    obtain ⟨x, hx⟩ := exists_exists_ne_zero_of_sum_ne_zero_ite_eq hz
    exact mem_image.2 ⟨x, mem_univ _, (hx p').symm⟩
  rw [sum_eq_zero, add_zero] at move
  · exact move.trans merge
  intro p' _
  rcases hOverBound p' with hc | hp
  · have hcard : #(univ.image (f' p')) ≤ 1 := card_le_one.2 (by simpa using hc)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h0 <;> simp [h0]
  · rw [Function.comp, hp, F.value_eq_zero_algebra_map_identity, mul_zero]

scoped instance instQuotient (s : Setoid Ω) : Fintype (Quotient s) := Fintype.ofFinite _

def submodule_card_power_estimates (s : Setoid Ω) : ℝ := Real.log (Nat.card (Quotient s))

def polynomialElimPos (G : Flat) (w : Ω → ℚ) (y : P → EuclideanPlane) (κ : P → Setoid Ω) : ℝ :=
  G.val (labelledTensor (elimPos w fun p => Quotient.mk (κ p)) y)

def setoid_tell_setoid (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : Setoid Ω := if p ∈ N then κ p ⊓ σ else κ p

def integralIdentity (y : P → EuclideanPlane) (S : Finset P) : ℝ := sinInProof (y '' S)

omit [Fintype Ω] in
theorem submodule_card_nonneg (s : Setoid Ω) : 0 ≤ submodule_card_power_estimates s := Real.log_natCast_nonneg _

theorem submodule_card_bound {s s' : Setoid Ω} (h : s ≤ s') : submodule_card_power_estimates s' ≤ submodule_card_power_estimates s := by
  have hle : Nat.card (Quotient s') ≤ Nat.card (Quotient s) :=
    Nat.card_le_card_of_surjective (Quotient.map id h) fun a => Quotient.inductionOn a fun x => ⟨⟦x⟧, rfl⟩
  rcases Nat.eq_zero_or_pos (Nat.card (Quotient s')) with h0 | h0
  · rw [submodule_card_power_estimates, h0, Nat.cast_zero, Real.log_zero]
    exact submodule_card_nonneg s
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)

omit [Fintype Ω] [Fintype P] in
theorem setoid_identity_hv_impl (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∈ N) :
    setoid_tell_setoid κ N σ p = κ p ⊓ σ := ite_eq_left h

omit [Fintype Ω] [Fintype P] in
theorem setoid_identity_trans (κ : P → Setoid Ω) {N : Finset P} (σ : Setoid Ω) {p : P} (h : p ∉ N) :
    setoid_tell_setoid κ N σ p = κ p := ite_eq_right h

omit [Fintype Ω] [Fintype P] in
theorem setoid_bound_integral_identity (κ : P → Setoid Ω) (N : Finset P) (σ : Setoid Ω) (p : P) : setoid_tell_setoid κ N σ p ≤ κ p := by
  unfold setoid_tell_setoid
  split_ifs
  exacts [inf_le_left, le_rfl]

omit [Fintype Ω] [Fintype P] in
theorem s_le_setoid {κ : P → Setoid Ω} {N : Finset P} {σ s : Setoid Ω} {p : P} (h : s ≤ κ p) (h' : p ∈ N → s ≤ σ) :
    s ≤ setoid_tell_setoid κ N σ p := by
  unfold setoid_tell_setoid
  split_ifs with hp
  exacts [le_inf h (h' hp), h]

omit [Fintype Ω] [Fintype P] in
theorem setoid_identity_integral_identity (κ : P → Setoid Ω) (σ : Setoid Ω) : setoid_tell_setoid κ ∅ σ = κ := by
  funext p
  simp [setoid_tell_setoid]

omit [Fintype Ω] [Fintype P] in
theorem setoid_identity_planar_tensor_families (κ : P → Setoid Ω) (N : Finset P) (q : P) (σ : Setoid Ω) :
    setoid_tell_setoid κ (insert q N) σ = setoid_tell_setoid (setoid_tell_setoid κ N σ) {q} σ := by
  funext p
  by_cases hq : p = q <;> by_cases hN : p ∈ N <;> simp_all [setoid_tell_setoid]

omit [Fintype P] [DecidableEq P] in
theorem vleft_eq_integral_identity (y : P → EuclideanPlane) (S : Finset P) : (vleft fun v : S => y v) = integralIdentity y S := by
  rw [vleft_eq_range, integralIdentity, Set.image_eq_range]
  rfl

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem integral_identity_le_vleft {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane} (h : ∀ p ∈ S, y p ∈ convexHull ℝ (Set.range y')) :
    integralIdentity y S ≤ vleft y' :=
  vleft_eq_integral_identity y S ▸ vleft_bound _ _ fun p => h p p.2

omit [Fintype P] [DecidableEq P] [DecidableEq P'] in
theorem vleft_le_integral_identity {y : P → EuclideanPlane} {S : Finset P} {y' : P' → EuclideanPlane} (h : ∀ i, ∃ p ∈ S, y p = y' i) : vleft y' ≤ integralIdentity y S :=
  vleft_eq_integral_identity y S ▸ vleft_bound _ _ fun i =>
    let ⟨p, hp, e⟩ := h i
    subset_convexHull ℝ _ ⟨⟨p, hp⟩, e⟩

variable (G : Flat) (w : Ω → ℚ)

theorem polynomial_bound_imp_le [Nonempty P] {y : P → EuclideanPlane} {y' : P' → EuclideanPlane} {κ : P → Setoid Ω} {κ' : P' → Setoid Ω}
    (h : ∀ p', κ' p' = ⊤ ∨ ∃ p, y p = y' p' ∧ κ p ≤ κ' p') : polynomialElimPos G w y' κ' ≤ polynomialElimPos G w y κ := by
  refine polynomial_bound_integral_identity G.toTensorValuation w _ _ y y' fun p' => (h p').imp (fun h0 x x' => Quotient.sound ?_) ?_
  · rw [h0]; trivial
  · rintro ⟨p, hp, hle⟩
    exact ⟨p, hp, fun x x' hx => Quotient.sound (hle (Quotient.exact hx))⟩

theorem inr_le [Nonempty P] (y : P → EuclideanPlane) {κ κ' : P → Setoid Ω} (h : ∀ p, κ p ≤ κ' p) :
    polynomialElimPos G w y κ' ≤ polynomialElimPos G w y κ :=
  polynomial_bound_imp_le G w fun p => .inr ⟨p, rfl, h p⟩

theorem polynomial_eq_setoid [Nonempty P] [∀ p, Fintype (Z p)] (f : ∀ p, Ω → Z p) (y : P → EuclideanPlane) :
    G.val (labelledTensor (elimPos w f) y) = polynomialElimPos G w y fun p => Setoid.ker (f p) :=
  le_antisymm (polynomial_bound_integral_identity G.toTensorValuation w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.exact h⟩)
    (polynomial_bound_integral_identity G.toTensorValuation w _ _ y y fun p => .inr ⟨p, rfl, fun _ _ h => Quotient.sound h⟩)

theorem value_nonpos_integral_identity (y : P → EuclideanPlane) {κ : P → Setoid Ω} (u : P) (h : ∀ p ≠ u, κ p = ⊤) : polynomialElimPos G w y κ ≤ 0 := by
  have h1 : polynomialElimPos G w y κ ≤ polynomialElimPos G w (fun _ : Unit => y u) fun _ => κ u := polynomial_bound_imp_le G w fun p => by
    by_cases hp : p = u
    exacts [.inr ⟨(), by rw [hp], by rw [hp]⟩, .inl (h p hp)]
  exact h1.trans (G.const _ _ fun _ _ => rfl).le

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
