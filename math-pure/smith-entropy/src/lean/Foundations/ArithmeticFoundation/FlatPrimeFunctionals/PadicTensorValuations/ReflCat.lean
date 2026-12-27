-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.CatIteEqLeft
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.Local

@[expose] public section

open Finset

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev SetoidCarrierReflCat (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def inlInrReflCat : Option (κ × E) → MoveCarrier E
  | none => .inl true
  | some q => .inr q.2

def subfieldReflCat (R : SetoidCarrierReflCat κ E Ω) (i : κ) : MoveCarrier E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def comapDistinct (r : ρ) (i : κ) : MoveCarrier E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def setoidCarrier (R : SetoidCarrierReflCat κ E Ω) (S : Finset (MoveCarrier E)) (M : Type) : SetoidCarrierReflCat κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (inlInrReflCat q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem iff_setoid_carrier_inl_inr {R : SetoidCarrierReflCat κ E Ω} {S : Finset (MoveCarrier E)} {q} {a b : Ω × M} :
    setoidCarrier R S M q a b ↔ R q a.1 b.1 ∧ (inlInrReflCat q ∈ S → a.2 = b.2) := Iff.rfl

theorem iff_subfield_setoid_carrier {R : SetoidCarrierReflCat κ E Ω} {S : Finset (MoveCarrier E)} (ho : .inl false ∈ S) (i : κ) (p : MoveCarrier E)
    (a b : Ω × M) : subfieldReflCat (setoidCarrier R S M) i p a b ↔ subfieldReflCat R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

structure RealDepData (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : GNonnegMonoGNonnegData (MoveCarrier E)
  v : Matrix ρ κ ℤ
  P : InjInjectiveCatData (MoveCarrier E)
  mvPolynomialReflCat : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace RealDepData
variable (C : RealDepData ρ κ E)

def encodeBound (R : SetoidCarrierReflCat κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → MoveCarrier E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (comapDistinct r i p, {ω' | subfieldReflCat R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem encode_bound_iff_comap_distinct (R : SetoidCarrierReflCat κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : MoveCarrier E) :
    C.encodeBound R (.inl (r, i, ω)) p = C.encodeBound R (.inl (r', i', ω')) p ↔
      comapDistinct r i p = comapDistinct r' i' p ∧ subfieldReflCat R i p ω ω' := by
  have hAevalIdentityUniformDyadicSamples (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [encodeBound, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : subfieldReflCat R i' p = subfieldReflCat R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, hAevalIdentityUniformDyadicSamples]

theorem injective_encode_bound_refl_cat (R : SetoidCarrierReflCat κ E Ω) : Function.Injective (C.encodeBound R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.encode_bound_iff_comap_distinct R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.encode_bound_iff_comap_distinct R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def inlGt (R : SetoidCarrierReflCat κ E Ω) : InjInjectiveCatData (MoveCarrier E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.encodeBound R
  inj := C.injective_encode_bound_refl_cat R

def wt (R : SetoidCarrierReflCat κ E Ω) (β : κ → ℝ) : (C.inlGt R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.mvPolynomialReflCat

def matrixDepReflCat (R : SetoidCarrierReflCat κ E Ω) (β : κ → ℝ) : ℝ := (C.inlGt R).val C.φ (.inl false) (C.wt R β)

theorem inl_gt_ne_zero_refl_cat [Nonempty Ω] (R : SetoidCarrierReflCat κ E Ω) : ∃ u, (C.inlGt R).c u ≠ 0 := by
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem matrix_dep_bound_padic_tensor_valuations [Nonempty Ω] (R : SetoidCarrierReflCat κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.matrixDepReflCat R β ≤ C.matrixDepReflCat R β' + c := by
  refine InjInjectiveCatData.add_bound_cat_ite_eq_left _ _ (C.inl_gt_ne_zero_refl_cat R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem matrix_dep_bound_refl_cat [Nonempty Ω'] {R' : SetoidCarrierReflCat κ E Ω'} {R : SetoidCarrierReflCat κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.matrixDepReflCat R' β ≤ C.matrixDepReflCat R β := by
  refine InjInjectiveCatData.valuation_le_mul_cat_ite_eq_left (N := C.inlGt R) (N' := C.inlGt R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.inl_gt_ne_zero_refl_cat R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.encode_bound_iff_comap_distinct R ..).1 hp
      refine (C.encode_bound_iff_comap_distinct R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.encode_bound_iff_comap_distinct R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem matrix_dep_identity [Nonempty Ω'] {R' : SetoidCarrierReflCat κ E Ω'} {R : SetoidCarrierReflCat κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.matrixDepReflCat R' β = C.matrixDepReflCat R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.matrix_dep_bound_refl_cat e e.injective (fun q a b => (h q a b).1) β)
    (C.matrix_dep_bound_refl_cat e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem matrix_dep_identity_padic_tensor_valuations [Nonempty Ω] [Fintype M] [Nonempty M] (R : SetoidCarrierReflCat κ E Ω) {S : Finset (MoveCarrier E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.matrixDepReflCat (setoidCarrier R S M) β = C.matrixDepReflCat R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := InjInjectiveCatData.cat_eq_log (N := C.inlGt R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.inl_gt_ne_zero_refl_cat R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine InjInjectiveCatData.aeval_eq_c (N := (C.inlGt R).cat Sum.isLeft ho m₀) (N' := C.inlGt (setoidCarrier R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.inl_gt_ne_zero_refl_cat _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.encode_bound_iff_comap_distinct R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.encode_bound_iff_comap_distinct (setoidCarrier R S M) ..).symm))
        rw [iff_subfield_setoid_carrier ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [InjInjectiveCatData.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (InjInjectiveCatData.add_bound_cat_ite_eq_left _ _ (C.inl_gt_ne_zero_refl_cat R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [inlGt, wt, encodeBound, comapDistinct]

theorem matrix_dep_identity_refl_cat [Nonempty Ω] (R : SetoidCarrierReflCat κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (MoveCarrier E)) (ho : ∀ k, .inl false ∈ S k) {R' : SetoidCarrierReflCat κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, inlInrReflCat p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.matrixDepReflCat R' β = C.matrixDepReflCat R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.matrix_dep_identity (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.matrix_dep_identity (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (setoidCarrier R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, iff_setoid_carrier_inl_inr, Fin.forall_fin_succ, and_assoc]),
      C.matrix_dep_identity_padic_tensor_valuations R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end RealDepData
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
