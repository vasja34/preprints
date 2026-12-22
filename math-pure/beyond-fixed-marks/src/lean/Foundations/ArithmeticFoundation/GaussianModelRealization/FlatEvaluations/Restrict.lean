-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ExpMulReflTransGen

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (vleft)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : KroneckerMapTraceEnd} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def HaveIPropDecidableCondition (a : KroneckerMapTraceEnd) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def LabCondition (a : KroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (p : EuclideanPlane) {M : Type} (lab : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → lab s = lab s'

theorem HaveIPropDecidableCondition.submatrix_identity_restrict (h : HaveIPropDecidableCondition a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra hNeInProof
  push Not at hNeInProof
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (hNeInProof s))

theorem sum_eq_single_ite_eq_right (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : HaveIPropDecidableCondition a μ φ := fun x => by
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ hNeInProof => ite_eq_right fun h => hNeInProof (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)

theorem HaveIPropDecidableCondition.up (h : HaveIPropDecidableCondition a μ φ) (c : ℝ) : HaveIPropDecidableCondition (a.up c) μ φ := h

theorem HaveIPropDecidableCondition.reindex_impl {S' : Type} [Fintype S'] (h : HaveIPropDecidableCondition a μ φ) (e : S' ≃ S) : HaveIPropDecidableCondition a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl

theorem HaveIPropDecidableCondition.restrict_impl {S' : Type} [Fintype S'] (h : HaveIPropDecidableCondition a μ φ) {f : S' → S} (hf : Function.Injective f)
    (h0 : ∀ s ∉ Set.range f, μ s = 0) : HaveIPropDecidableCondition a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm

theorem HaveIPropDecidableCondition.value_eq_zero_restrict [IsEmpty S] (h : HaveIPropDecidableCondition a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 := by
  have : a.T = 0 := funext fun x => by rw [h x]; simp
  simp [KroneckerMapTraceEnd.ex, this]

theorem add_identity_flat_evaluations (a : KroneckerMapTraceEnd) (c : ℝ) (x) : (a.up c).supportLeUniv x = a.supportLeUniv x + c :=
  (add_assoc _ _ _).symm

open Classical in
def univImageRestrict (a b : KroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : ZModPlaceHpRecData ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset EuclideanPlane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun hvImpl => by rw [h v (Subtype.ext hvImpl)]
    · exact forall_congr' fun v => forall_congr' fun hvImpl => by rw [h' v (Subtype.ext hvImpl)]

theorem x_identity_restrict (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (univImageRestrict a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have hz := h ((univImageRestrict a b φ ψ).p v)
  simp only [univImageRestrict, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)

open Classical in
theorem univ_image_identity (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (univImageRestrict a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra hNeInProof
    exact hx (x_identity_restrict hk fun z => prod_ne_zero_iff.1 hNeInProof z (mem_univ z))

theorem HaveIPropDecidableCondition.eval_distinct (ha : HaveIPropDecidableCondition a μ φ) (hb : HaveIPropDecidableCondition b μ ψ) (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.supportLeUniv (φ s) ≤ b.supportLeUniv (ψ s)) : a.ZXCondition b := by
  classical
  refine KroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.eval_distinct ⟨univImageRestrict a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hNeInProof => by rw [ite_eq_right hNeInProof, mul_zero]) (by simp), univ_image_identity hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.submatrix_identity_restrict hx'
    rw [x_identity_restrict hk hA]
    exact hw s

theorem HaveIPropDecidableCondition.sum_le_card (ha : HaveIPropDecidableCondition a μ φ) (hb : HaveIPropDecidableCondition b μ ψ) (hk : ∀ v, LabCondition b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.supportLeUniv (φ s) ≤ b.supportLeUniv (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← KroneckerMapTraceEnd.exp_identity_eval_eq_zero]
  exact (ha.eval_distinct (hb.up c) hk fun s => (hw s).trans_eq (add_identity_flat_evaluations b c _).symm).sum_le_card F hG

def recRestrict {S' : Type} (a b : KroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') : ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem HaveIPropDecidableCondition.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : HaveIPropDecidableCondition a μ φ)
    (hb : HaveIPropDecidableCondition b ν ψ) : HaveIPropDecidableCondition (a.mul b) (fun s => μ s.1 * ν s.2) (recRestrict a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : x = recRestrict a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra hNeInProof
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hNeInProof
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]

theorem m_gt {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M] (y : V → EuclideanPlane) :
    HaveIPropDecidableCondition (KroneckerMapTraceEnd.mvPolynomialIdentity M y) (fun _ : M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine sum_eq_single_ite_eq_right (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra hNeInProof
  exact hx (ite_eq_right fun h => hNeInProof (h v v₀))

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : KroneckerMapTraceEnd) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (lab : S → M) (q : Q → EuclideanPlane) : KroneckerMapTraceEnd where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  hFinitePlaceIdentity := Sum.rec a.hFinitePlaceIdentity fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => lab s)
    if x = Sum.rec (φ s) (fun _ => lab s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  finsuppStrictBound := a.finsuppStrictBound

def labRestrict (a : KroneckerMapTraceEnd) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (lab : S → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (ext a μ φ lab q).X v := Sum.rec (φ s) fun _ => lab s

theorem lab_restrict (lab : S → M) (q : Q → EuclideanPlane) : HaveIPropDecidableCondition (ext a μ φ lab q) μ (labRestrict a μ φ lab q) := fun _ => rfl

theorem lab_identity_restrict (lab : S → M) (q : Q → EuclideanPlane) (s : S) :
    (ext a μ φ lab q).supportLeUniv (labRestrict a μ φ lab q s) = a.supportLeUniv (φ s) :=
  congrArg (· + a.finsuppStrictBound) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

theorem LabCondition.ext {p : EuclideanPlane} {N : Type} {l : S → N} (h : LabCondition a φ p l) (lab : S → M) (q : Q → EuclideanPlane) :
    LabCondition (ext a μ φ lab q) (labRestrict a μ φ lab q) p l :=
  fun s s' hs => h s s' fun v hvImpl => hs (.inl v) hvImpl

theorem lab_condition_lab (lab : S → M) (q : Q → EuclideanPlane) (p : Q) :
    LabCondition (ext a μ φ lab q) (labRestrict a μ φ lab q) (q p) lab :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem lab_condition_gt (v : a.V) : LabCondition a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem LabCondition.mono {p : EuclideanPlane} {N N' : Type} {l : S → N} {l' : S → N'} (h : LabCondition a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : LabCondition a φ p l' := fun s s' hs => hl s s' (h s s' hs)

def recGtRestrict (a : KroneckerMapTraceEnd) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (a.recGt v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem HaveIPropDecidableCondition.rec_gt (h : HaveIPropDecidableCondition a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HaveIPropDecidableCondition (a.recGt v₀ c q) μ (recGtRestrict a φ v₀ c q) := fun x => by
  classical
  simp only [KroneckerMapTraceEnd.recGt]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm

omit [Fintype S] in
theorem inl_identity_fam_box (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    (a.recGt v₀ c q).supportLeUniv (recGtRestrict a φ v₀ c q s) = a.supportLeUniv (φ s) :=
  congrArg (· + a.finsuppStrictBound) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
