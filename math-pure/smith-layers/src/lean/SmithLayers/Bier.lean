module

public import SmithLayers.Changes
public import SmithLayers.Free

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

open Finset
variable {n d : ℕ} {G : Type} [AddCommGroup G]

theorem reflect_level {e : ℕ} (hn : n=d+e) (X : Mask → G) (T : Mask) (t : T ⊆ range n) :
    moment n d (fun R => X (range n \ R)) T =
      ∑ R ∈ layer n e, if Disjoint T R then X R else 0 := by
  unfold moment
  refine sum_bij (fun R _ => range n \ R) ?_ ?_ ?_ ?_
  · intro R h
    obtain ⟨s,c⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset s,card_range,c]; omega⟩
  · intro U a V b eq
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp a).1,
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp b).1] using congrArg (fun X => range n \ X) eq
  · intro U a
    obtain ⟨s,c⟩ := mem_powersetCard.mp a
    exact ⟨_,mem_powersetCard.mpr ⟨sdiff_subset (s:=range n) (t:=U),
      by rw [card_sdiff_of_subset s,card_range,c]; omega⟩,Finset.sdiff_sdiff_eq_self s⟩
  · intro R h
    have u : T ⊆ R ↔ Disjoint T (range n \ R) := by
      rw [disjoint_left]
      exact ⟨fun s _ h k => (mem_sdiff.mp k).2 (s h),fun g _ h => by_contra (fun b => g h (mem_sdiff.mpr ⟨t h,b⟩))⟩
    simp only [u]


theorem separate_level (hd : d ≤ n) (X : Mask → G)
    (h : ∀ T ∈ tags n (min d (n-d)), moment n d X T = 0) :
    ∀ R ∈ layer n d, X R = 0 := by
  by_cases c : 2*d ≤ n
  · rw [min_eq_left (by omega : d ≤ n-d)] at h
    exact separate c _ h
  rw [min_eq_right (by omega : n-d ≤ d)] at h
  have a : ∀ R ∈ layer n (n-d), X (range n \ R) = 0 := by
    refine separate (by omega) (fun R => X (range n \ R)) ?_
    intro T t
    obtain ⟨sub,g,le⟩ := is_tag.mp t
    rw [reflect_level (e:=d) (by omega) X T sub]
    exact disjoint_sum X fun U u => h U
      (is_tag.mpr ⟨u.trans sub, hereditary g u, (card_le_card u).trans le⟩)
  intro R r
  obtain ⟨s,k⟩ := mem_powersetCard.mp r
  have u := a (range n \ R) (mem_powersetCard.mpr ⟨sdiff_subset, by
    rw [card_sdiff_of_subset s, card_range, k]⟩)
  rwa [Finset.sdiff_sdiff_eq_self s] at u

def incidence (n d j : ℕ) : Matrix ↥(tags n j) ↥(layer n d) ℤ :=
  Matrix.of fun T R => if T.val ⊆ R.val then 1 else 0

theorem act_moment {j : ℕ} (X : ↥(layer n d) → G) (T : ↥(tags n j)) :
    act (incidence n d j) X T = moment n d (extend X) T.val := by
  unfold act moment
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro R _
  simp only [incidence, Matrix.of_apply, extend, R.property, ↓reduceDIte, ite_smul, one_smul,
    zero_smul]

theorem basis_size (hd : d ≤ n) :
    Fintype.card ↥(tags n (min d (n-d))) = Fintype.card ↥(layer n d) := by
  rw [Fintype.card_coe, Fintype.card_coe, tag_count (by omega), layer,
    card_powersetCard, card_range]
  rcases le_total d (n-d) with c|c
  · rw [min_eq_left c]
  · rw [min_eq_right c, Nat.choose_symm hd]

/-- A two-sided integer inverse on every level. Testing the quotient by the
rows prevents a finite-target bijection from hiding a nonunit index. -/
theorem bier_basis (hd : d ≤ n) :
    let U := incidence n d (min d (n-d))
    ∃ V : Matrix ↥(layer n d) ↥(tags n (min d (n-d))) ℤ, V * U = 1 ∧ U * V = 1 := by
  refine left_of_tests (basis_size hd) ?_
  intro G _ X e
  have a := separate_level hd (extend X) (fun T t =>
    (act_moment X (⟨T,t⟩ : ↥(tags n (min d (n-d))))).symm.trans (congrFun e _))
  funext R
  simpa [extend, R.property] using a R R.property

theorem all_coordinates (b : 2*d ≤ n) :
    Function.Bijective (coordinates (n:=n) (d:=d) (G:=G)) := by
  have a := bier_basis (n:=n) (d:=d) (by omega)
  rw [min_eq_left (by omega : d ≤ n-d)] at a
  obtain ⟨V,v,w⟩ := a
  have e : coordinates (n:=n) (d:=d) (G:=G) = act (incidence n d d) :=
    funext fun X => funext fun T => (act_moment X T).symm
  rw [e]
  exact Function.bijective_iff_has_inverse.mpr ⟨act V,
    fun x => by rw [compose, v, identity], fun x => by rw [compose, w, identity]⟩

end SmithLayers.Integral
