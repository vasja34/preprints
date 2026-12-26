module

public import SmithLayers.BasisChange

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {R : Type} [CommRing R] {A B C E I : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I]
  {M : SubmoduleSystem.{0} R}

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem map_sum (J : Matrix E A R) (K : Matrix E B R) (P : M.Sub A) (Q : M.Sub B) :
    (P.directSum Q).map (Matrix.fromCols J K) = P.map J ⊔ Q.map K := by
  apply Sub.ext
  intro x
  rw [Sub.spec_iff_top, Sub.coe_sup_subspace, Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,⟨_,hy.1,rfl⟩, _, ⟨_,hy.2,rfl⟩, (arithmetic_action_from_cols J K y).symm⟩
  rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨Sum.elim y z, ⟨hy,hz⟩, arithmetic_action_from_cols _ _ _⟩

omit [DecidableEq A] in
theorem amp_recover (J : Matrix E A R) (L : Matrix A E R) (π : Matrix C E R)
    (U : Matrix E C R) (e : J * L + U * π = 1) (x : I × E → M.W) :
    arithmeticAction M.W (amp I J) (arithmeticAction M.W (amp I L) x) +
      arithmeticAction M.W (amp I U) (arithmeticAction M.W (amp I π) x) = x := by
  rw [arithmetic_action_identity_comm, arithmetic_action_identity_comm,
    ← arithmetic_action_identity_submodule_system, ← amp_mul, ← amp_mul, ← amp_add, e,
    amp_one, arithmetic_action_eq_eval]

/-- Decompose a target vector in the two images, with a possibly redundant
system of quotient rows. Only the first image has to be complemented. -/
theorem quotient_test {J : Matrix E A R} {π : Matrix C E R} (s : QuotientRows J π)
    (P H : M.Sub I) :
    (copies A P).map (amp I J) ⊔ copies E H =
      (copies C H).comap (amp I π) ⊓ copies E (P ⊔ H) := by
  obtain ⟨L,U,_,z,e⟩ := s
  refine le_antisymm (le_inf (sup_le ?_ ?_) ?_) ?_
  · rw [← Sub.comap_submodule_iff, Sub.h_identity, ← amp_mul, z, amp_zero,
      Sub.matrix_eq_bot]
    exact bot_le
  · exact Sub.comap_submodule_iff.mp (copies_map H π)
  · rw [copies_sup]
    exact sup_le_sup_right (copies_map P J) _
  · rw [copies_sup]
    intro x hx
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp hx.2
    have hu : arithmeticAction M.W (amp I U) (arithmeticAction M.W (amp I π) x)
        ∈ (copies E H).1 := copies_map H U ⟨_,hx.1,rfl⟩
    have la : arithmeticAction M.W (amp I L) y ∈ (copies A P).1 :=
      copies_map P L ⟨y,hy,rfl⟩
    have lb : arithmeticAction M.W (amp I L) z ∈ (copies A H).1 :=
      copies_map H L ⟨z,hz,rfl⟩
    have jb : arithmeticAction M.W (amp I J) (arithmeticAction M.W (amp I L) z)
        ∈ (copies E H).1 := copies_map H J ⟨_, lb, rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, ⟨_,la,rfl⟩, _, (copies E H).1.add_mem jb hu, ?_⟩
    rw [← add_assoc, ← map_add, ← map_add, eq, amp_recover (M := M) J L π U e]

theorem split_preimage {J : Matrix E A R} {K : Matrix E B R} {π : Matrix C E R}
    (s : QuotientRows J π) (k : Retracts K) (P H : M.Sub I) :
    ((copies A P).map (amp I J) ⊔ copies E H).comap (amp I K) =
      (copies C H).comap (amp I (π * K)) ⊓ copies B (P ⊔ H) := by
  obtain ⟨L,l⟩ := k
  rw [quotient_test s, Sub.comap_submodule_identity_order_on_submodules,
    pre_copies _ l, Sub.comap_eq_v, amp_mul]

def pairMap (I : Type) [DecidableEq I] (J : Matrix E A R) (K : Matrix E B R) :=
  Matrix.fromCols (amp I J) (amp I K)

def pairInput (A B : Type) [Fintype A] [Fintype B] (S T : M.Sub I) :=
  (copies A S).directSum (copies B T)

theorem split_size (L : MeasuredSubmoduleSystem.{0} R) (P Q H : L.Sub I)
    {J : Matrix E A R} {K : Matrix E B R} {π : Matrix C E R} {q : B → R}
    (s : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    L.rel ((pairInput A B P Q).map (pairMap I J K)) (copies E H) =
      Fintype.card A * L.rel P H + ∑ b, toll L P Q H (q b) := by
  obtain ⟨V,v⟩ : Retracts J := ⟨s.choose, s.choose_spec.choose_spec.1⟩
  rw [pairInput, pairMap, map_sum, join_rel, image_rel, image_rel, pre_copies _ v,
    copies_rel, split_preimage s k, change_tests L P Q H g]

omit [DecidableEq E] in
/-- Without a first input, use the full submodule in the vacuous test. -/
theorem one_size (L : MeasuredSubmoduleSystem.{0} R) (Q H : L.Sub I)
    {G : Matrix E B R} {q : B → R} (g : Presents G q) :
    L.rel ((copies B Q).map (amp I G)) (copies E H) =
      ∑ b, toll L ⊤ Q H (q b) := by
  rw [image_rel, ← change_tests L ⊤ Q H g, top_sup_eq, copies_top, inf_top_eq]

end SmithLayers.Measure
