-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.IteNeRightIffReducible

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory

section tot
variable (a : KroneckerMapTraceEnd) {M : Type} [Fintype M] (v₀ : a.V)

theorem inl_identity_fam_box {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  have : (a.recGt v₀ c q).supportLeUniv z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.finsuppStrictBound :=
    congrArg (· + a.finsuppStrictBound) (Fintype.sum_sum_type _)
  simpa [KroneckerMapTraceEnd.supportLeUniv] using this

theorem add_identity_triv (g : a.X v₀ → ℝ) (x) : (a.recPlanarTensorFamilies v₀ g).supportLeUniv x = a.supportLeUniv x + g (x v₀) := by
  have : (a.recPlanarTensorFamilies v₀ g).supportLeUniv x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.finsuppStrictBound := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, KroneckerMapTraceEnd.supportLeUniv]
  ring

theorem inl_identity_triv (c : a.X v₀ → M) (Y : M → KroneckerMapTraceEnd) (z) : (a.recInlKroneckerTrace v₀ c Y).supportLeUniv z =
    a.supportLeUniv (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).finsuppStrictBound +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.recInlKroneckerTrace v₀ c Y).supportLeUniv z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).finsuppStrictBound else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.finsuppStrictBound := by
    refine (congrArg (· + a.finsuppStrictBound) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, KroneckerMapTraceEnd.supportLeUniv]
  ring
end tot

def triv : KroneckerMapTraceEnd := KroneckerMapTraceEnd.mvPolynomialIdentity (V := Empty) Unit Empty.elim

theorem triv_eq_one (x) : triv.T x = 1 := by simp [triv, KroneckerMapTraceEnd.mvPolynomialIdentity]

theorem triv_ne_zero : triv.T ≠ 0 := fun h => one_ne_zero ((triv_eq_one fun u : Empty => u.elim).symm.trans (congrFun h _))

namespace SubringIsomorphic
variable {H : PostCarrierPostNode} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def cutOutInWeightGt (H : PostCarrierPostNode) (K : Type) [Fintype K] : SubringIsomorphic H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : SubringIsomorphic H K') (Z : SubringIsomorphic H K) (h s : ℝ)

def cardEqAlgebraMap : Bool → KroneckerMapTraceEnd := Bool.rec triv (P.recZMod h h)

def comapIdentityProdConstOneEmpty : KroneckerMapTraceEnd := ((cutOutInWeightGt H K ⊞ Z).recZMod h s).recInlKroneckerTrace .o (lab (cutOutInWeightGt H K) Z h s .o) (cardEqAlgebraMap P h)

def symDistinctRecZMod : KroneckerMapTraceEnd := ((P.symDistinct K ⊞ Z).recZMod h s).recGt .o (lab (P.symDistinct K) Z h s .o) H.d

def recTriv (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (symDistinctRecZMod P Z h s).X v := Sum.rec (WeierstrassCurveSubmodule.recIsomorphic a b k x) β

def comapIdentityTriv (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.recZMod h h).X v)) :
    ∀ v, (comapIdentityProdConstOneEmpty P Z h s).X v :=
  Sum.rec (WeierstrassCurveSubmodule.recIsomorphic a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem x_eq_rec (x : ∀ v, (symDistinctRecZMod P Z h s).X v) : ∃ a b k y β, x = recTriv P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hidImpl l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem x_eq_comap_identity_triv (x : ∀ v, (comapIdentityProdConstOneEmpty P Z h s).X v) : ∃ a b k x' y, x = comapIdentityTriv P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hidImpl l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def recZModTriv (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.recZMod h h).X v) :=
  WeierstrassCurveSubmodule.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def blankInProof (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (symDistinctRecZMod P Z h s).X v) : ∀ v, (comapIdentityProdConstOneEmpty P Z h s).X v :=
  comapIdentityTriv P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (blankInProof (fun l => x (.inl (.hidImpl l))) fun l => x (.inr l))
    (recZModTriv P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.hidImpl l))) fun l => x (.inr l))

theorem rec_eq_comap_identity_split (a b k x β) : split P Z h s (recTriv P Z h s a b k x β) =
    comapIdentityTriv P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blankInProof x β) (recZModTriv P Z h a b x β) := rfl

theorem loc_comap_identity : Loc (symDistinctRecZMod P Z h s) (comapIdentityProdConstOneEmpty P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.hidImpl l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.hidImpl l)) rfl)

theorem injective_in_proof_triv : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := x_eq_rec P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := x_eq_rec P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have b1_impl : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have b2_impl : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have b3_impl : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have k1Impl : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.hidImpl l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .hidImpl l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [k1Impl]

open Classical in
theorem rec_eq_is_left (a b k x β) : (symDistinctRecZMod P Z h s).T (recTriv P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.symDistinct K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem comap_identity_inr {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (WeierstrassCurveSubmodule.recIsomorphic a' b' k' x' v)) :
    KroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) true (cardEqAlgebraMap P h true).T (fun p => comapIdentityTriv P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  arithmetic_action_identity_arithmetic_action (X := fun m => (cardEqAlgebraMap P h m).X) (i := true) (x := WeierstrassCurveSubmodule.recIsomorphic a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem comap_identity_inr_triv {a b k x y} (hy : ∀ v, y v = none) :
    KroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) false (cardEqAlgebraMap P h false).T (fun p => comapIdentityTriv P Z h s a b k x y (.inr p)) = 1 :=
  (arithmetic_action_identity_arithmetic_action (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (triv_eq_one _)

theorem comap_identity_identity_cut_out_in_weight_gt (a b k x y) : (comapIdentityProdConstOneEmpty P Z h s).T (comapIdentityTriv P Z h s a b k x y) = (cutOutInWeightGt H K ⊞ Z).T a b k x *
    KroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) a.isLeft (cardEqAlgebraMap P h a.isLeft).T fun p => comapIdentityTriv P Z h s a b k x y (.inr p) :=
  rfl

theorem inl_identity_rcases {a b k x y} (hx : (comapIdentityProdConstOneEmpty P Z h s).T (comapIdentityTriv P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (WeierstrassCurveSubmodule.recIsomorphic a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [comap_identity_identity_cut_out_in_weight_gt] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := ite_ne_right_iff_exists_ne_zero_of_sum_ne_ne (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem rec_eq_comap_identity_triv (a b k' k x) : split P Z h s (recTriv P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    comapIdentityTriv P Z h s (.inl ()) (.inl k) k H.blank fun v => some (WeierstrassCurveSubmodule.recIsomorphic a b k' x v) := by
  rw [rec_eq_comap_identity_split]
  congr 1
  funext v
  cases v <;> rfl

theorem rec_eq_comap_identity (a b k x) : split P Z h s (recTriv P Z h s (.inr a) (.inr b) k x fun _ => false) =
    comapIdentityTriv P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [rec_eq_comap_identity_split]
  congr 1
  funext v
  cases v <;> rfl

theorem rec_identity_planar_tensor_families (x) (hx : (comapIdentityProdConstOneEmpty P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (recTriv P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (recTriv P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := x_eq_comap_identity_triv P Z h s x
  rcases inl_identity_rcases P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [rec_eq_comap_identity_triv, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [rec_eq_comap_identity, funext hy]⟩

theorem rec_identity_triv (x) (hx : (symDistinctRecZMod P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = recTriv P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = recTriv P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := x_eq_rec P Z h s x
  rw [rec_eq_is_left] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem rec_eq_comap_identity_sym_distinct_rec_z_mod (a b k' k x) : (symDistinctRecZMod P Z h s).T (recTriv P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (comapIdentityProdConstOneEmpty P Z h s).T (split P Z h s (recTriv P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [rec_eq_comap_identity_triv, comap_identity_identity_cut_out_in_weight_gt, rec_eq_is_left]
  exact Eq.trans (by simp) (congrArg _ (comap_identity_inr P Z h s fun _ => rfl).symm)

theorem rec_eq_comap_identity_planar_tensor_families (a b k x) : (symDistinctRecZMod P Z h s).T (recTriv P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (comapIdentityProdConstOneEmpty P Z h s).T (split P Z h s (recTriv P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [rec_eq_comap_identity, comap_identity_identity_cut_out_in_weight_gt, rec_eq_is_left]
  exact Eq.trans (by simp) (congrArg _ (comap_identity_inr_triv P Z h s fun _ => rfl).symm)

theorem comap_identity_identity_triv (x) : (symDistinctRecZMod P Z h s).T x = (comapIdentityProdConstOneEmpty P Z h s).T (split P Z h s x) := by
  by_cases h1 : (symDistinctRecZMod P Z h s).T x = 0
  · by_contra hNeInProof
    rcases rec_identity_planar_tensor_families P Z h s _ fun h2 => hNeInProof (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact hNeInProof (injective_in_proof_triv P Z h s e ▸ rec_eq_comap_identity_sym_distinct_rec_z_mod P Z h s a b k' k y)
    · exact hNeInProof (injective_in_proof_triv P Z h s e ▸ rec_eq_comap_identity_planar_tensor_families P Z h s a b k y)
  · rcases rec_identity_triv P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [rec_eq_comap_identity_sym_distinct_rec_z_mod P Z h s a b k' k y, rec_eq_comap_identity_planar_tensor_families P Z h s a b k y]

theorem comap_identity_eq_elim (a b k x y) : (comapIdentityProdConstOneEmpty P Z h s).supportLeUniv (comapIdentityTriv P Z h s a b k x y) =
    (cutOutInWeightGt H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.recZMod h h).wt v) := by
  have h0 : ∀ m, (cardEqAlgebraMap P h m).finsuppStrictBound = 0 := by rintro (_ | _) <;> rfl
  refine (inl_identity_triv _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← rec_z_mod_eq_sum (cutOutInWeightGt H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem comap_identity_identity_planar_tensor_families (x) (hx : (symDistinctRecZMod P Z h s).T x ≠ 0) : (symDistinctRecZMod P Z h s).supportLeUniv x = (comapIdentityProdConstOneEmpty P Z h s).supportLeUniv (split P Z h s x) := by
  refine (inl_identity_fam_box _ _ _ _ _).trans ?_
  rcases rec_identity_triv P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [rec_eq_comap_identity_triv, comap_identity_eq_elim]
    refine (rec_z_mod_eq_sum (P.symDistinct K ⊞ Z) h s _ _ _ _).trans ?_
    have := rec_z_mod_eq_sum P h h a b k' y
    simp only [KroneckerMapTraceEnd.supportLeUniv, add_zero] at this
    simp [H.hBlankEqZero, this]
  · rw [rec_eq_comap_identity, comap_identity_eq_elim]
    refine (rec_z_mod_eq_sum (P.symDistinct K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem z_x_condition_comap_identity : (symDistinctRecZMod P Z h s).ZXCondition (comapIdentityProdConstOneEmpty P Z h s) ∧ (comapIdentityProdConstOneEmpty P Z h s).ZXCondition (symDistinctRecZMod P Z h s) :=
  push_inj (split P Z h s) (loc_comap_identity P Z h s) (injective_in_proof_triv P Z h s) (comap_identity_identity_triv P Z h s)
    (fun x hx => by rcases rec_identity_planar_tensor_families P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (comap_identity_identity_planar_tensor_families P Z h s)

end SubringIsomorphic
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
