module

public import SmithLayers.Tags
public import Mathlib.Tactic.Abel

@[expose] public section
namespace SmithLayers
open Finset
variable {G : Type*} [AddCommGroup G] {n d : ℕ} {T : Mask}

def moment (n d : ℕ) (X : Mask → G) (T : Mask) :=
  ∑ R ∈ layer n d, if T ⊆ R then X R else 0

theorem disjoint_sum (X : Mask → G) (h : ∀ U ⊆ T, moment n d X U = 0) :
    (∑ R ∈ layer n d, if Disjoint T R then X R else 0) = 0 := by
  induction T using Finset.induction_on generalizing X with
  | empty => simpa [moment] using h ∅ (Subset.refl _)
  | @insert a T _ ih =>
    have h₀ := ih X (fun U s => h U (s.trans (subset_insert a T)))
    have h₁ := ih (fun R => if a ∈ R then X R else 0) (by
      intro U s
      rw [← h (insert a U) (insert_subset_insert a s)]
      apply sum_congr rfl
      intro R _
      simp only [insert_subset_iff]
      split_ifs <;> aesop)
    refine Eq.trans ?_ ((congrArg₂ (· - ·) h₀ h₁).trans (sub_zero _))
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro R _
    simp only [disjoint_insert_left]
    split_ifs <;> simp_all

theorem reflected (e : n=2*d+1) (X : Mask → G) (T : Mask) (t : T ⊆ range n) :
    moment n d (fun R => X (range n \ R)) T =
      ∑ R ∈ layer n (d+1), if Disjoint T R then X R else 0 := by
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

theorem separate (b : 2*d ≤ n) (X : Mask → G)
    (h : ∀ T ∈ tags n d, moment n d X T = 0) : ∀ R ∈ layer n d, X R = 0 := by
  induction n generalizing d X with
  | zero =>
    have hd : d=0 := by omega
    subst d
    simpa [moment] using h ∅ (is_tag.mpr ⟨empty_subset _,good_empty,by simp⟩)
  | succ n ih =>
    cases d with
    | zero =>
      simpa [moment] using h ∅ (is_tag.mpr ⟨empty_subset _,good_empty,by simp⟩)
    | succ d =>
      have split (T : Mask) :
          moment (n+1) (d+1) X T = moment n (d+1) X T +
            ∑ R ∈ layer n d, if T ⊆ insert n R then X (insert n R) else 0 := by
        unfold moment layer
        rw [range_add_one,powersetCard_succ_insert notMem_range_self,
          sum_union (apart (fun _ u => (mem_powersetCard.mp u).1)),
          sum_image (insert_injective (fun _ u => (mem_powersetCard.mp u).1))]
      have up : ∀ R ∈ layer n d, X (insert n R) = 0 := by
        apply ih (by omega) (fun R => X (insert n R))
        intro T t
        have a := h (insert n T) (by rw [split_tags b]; exact mem_union_right _ (mem_image_of_mem _ t))
        rw [split] at a
        have z : moment n (d+1) X (insert n T) = 0 := by
          apply sum_eq_zero
          intro R u
          simp [insert_subset_iff,none_last (mem_powersetCard.mp u).1]
        rw [z,zero_add] at a
        rw [← a]
        apply sum_congr rfl
        intro R _
        simp [subset_insert_iff, none_last (is_tag.mp t).1]
      have low : ∀ T ∈ tags n (d+1), moment n (d+1) X T = 0 := by
        intro T t
        have a := h T (by rw [split_tags b]; exact mem_union_left _ t)
        rw [split,sum_eq_zero (fun R u => by simp [up R u]),add_zero] at a
        exact a
      intro R u
      unfold layer at u
      rw [range_add_one,powersetCard_succ_insert notMem_range_self,mem_union] at u
      rcases u with u|u
      · by_cases c : 2*(d+1) ≤ n
        · exact ih c X low R u
        have e : n=2*d+1 := by omega
        have a : ∀ U ∈ layer n d, X (range n \ U) = 0 := by
          apply ih (by omega) (fun U => X (range n \ U))
          intro T t
          obtain ⟨s,g,k⟩ := is_tag.mp t
          rw [reflected e X T s]
          exact disjoint_sum X (fun U v => low U (is_tag.mpr
            ⟨v.trans s,hereditary g v,(card_le_card v).trans (by omega)⟩))
        obtain ⟨s,k⟩ := mem_powersetCard.mp u
        have z := a (range n \ R) (mem_powersetCard.mpr ⟨sdiff_subset,by
          rw [card_sdiff_of_subset s, card_range,k]; omega⟩)
        rwa [Finset.sdiff_sdiff_eq_self s] at z
      · obtain ⟨U,v,rfl⟩ := mem_image.mp u
        exact up U v

def extend (X : ↥(layer n d) → G) (R : Mask) : G := if h : R ∈ layer n d then X ⟨R,h⟩ else 0

noncomputable def coordinates (X : ↥(layer n d) → G) (T : ↥(tags n d)) :=
  moment n d (extend X) T

theorem integral_coordinates [Fintype G] (b : 2*d ≤ n) :
    Function.Bijective (coordinates (n:=n) (d:=d) (G:=G)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro X Y e
    have z : ∀ T ∈ tags n d, moment n d (fun R => extend X R - extend Y R) T = 0 := by
      intro T t
      rw [← sub_eq_zero.mpr (show moment n d (extend X) T = moment n d (extend Y) T from
        congrFun e ⟨T,t⟩)]
      unfold moment
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro R _
      split <;> simp
    funext R
    simpa [extend,R.property,sub_eq_zero] using separate b _ z R R.property
  · simp [tag_count b,layer]
end SmithLayers
