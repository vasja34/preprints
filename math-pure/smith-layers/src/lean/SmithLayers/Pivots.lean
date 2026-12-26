module

public import SmithLayers.Cut
@[expose] public section
namespace SmithLayers
open Finset
variable {G : Type*} [AddCommGroup G] {r j d : ℕ}

theorem exists_tag (h : j ≤ r) : ∃ T ∈ tags (2*r) j, T.card = j := by
  have c : (Ico r (r+j)).card = j := by simp
  refine ⟨Ico r (r+j),is_tag.mpr ⟨?_,?_,c.le⟩,c⟩
  · intro i u
    rw [mem_range]
    rw [mem_Ico] at u
    omega
  · intro U v i u
    have a := (card_le_card v).trans c.le
    have b : U ⊆ Ico r i :=
      fun x e => mem_Ico.mpr ⟨(mem_Ico.mp (v e)).1,mem_range.mp (u e)⟩
    have z := card_le_card b
    rw [Nat.card_Ico] at z
    omega

def reduced (r : ℕ) (x : G) (f : ℕ → G) : Prop :=
  (∀ d, 0 < d → d < r → r.choose d • x + (2*r).choose d • f d = 0) ∧
  ∀ j d, 0 < j → j < d → d < r →
    (2*r-j).choose (d-j) • f d = (r-j).choose (d-j) • f j

def pivots (r : ℕ) (M : Mask → G) (f : ℕ → G) : Prop :=
  ∀ T, T ⊆ range (2*r) → good T → 0 < T.card → T.card < r → M T = -f T.card

/-- No rank or Smith hypothesis. These are all equations on the complemented layers. -/
theorem pivot_iff (r : ℕ) (X : Mask → G) (f : ℕ → G) :
    (∀ d, 0 < d → d < r → ∀ Y ∈ layer (2*r) d, ordinary r X f Y = 0) ↔
    pivots r (moment (2*r) r X) f ∧ reduced r (moment (2*r) r X ∅) f := by
  let M := moment (2*r) r X
  have a (d) (b : 0 < d) (c : d < r) := cut_equations X f c.le
  have step (T : Mask) (p : M T = -f T.card) (d) :
      weighted r d M f T = 0 ↔ (2*r-T.card).choose (d-T.card) • f d =
        (r-T.card).choose (d-T.card) • f T.card := by
    rw [weighted,p,smul_neg,neg_add_eq_zero]
    exact eq_comm
  constructor
  · intro H
    have v : pivots r M f := by
      intro T t g p c
      have b := (a _ p c).mp (H _ p c) T (is_tag.mpr ⟨t,g,le_rfl⟩)
      simpa [M,weighted,← eq_neg_iff_add_eq_zero] using b
    refine ⟨v,?_,?_⟩
    · intro d p c
      simpa [weighted] using (a _ p c).mp (H _ p c) ∅
        (is_tag.mpr ⟨empty_subset _,good_empty,by simp⟩)
    · intro j d p q c
      obtain ⟨T,t,k⟩ := exists_tag (show j ≤ r by omega)
      obtain ⟨u,g,_⟩ := is_tag.mp t
      have e := (step T (v T u g (by omega) (by omega)) d).mp
        ((a _ (by omega) c).mp (H _ (by omega) c) T (is_tag.mpr ⟨u,g,by omega⟩))
      rwa [k] at e
  · rintro ⟨v,u,w⟩ d p c
    apply (a d p c).mpr
    intro T t
    obtain ⟨s,g,h⟩ := is_tag.mp t
    by_cases e : T.card=0
    · obtain rfl := card_eq_zero.mp e
      simpa [weighted] using u d p c
    apply (step T (v T s g (by omega) (by omega)) d).mpr
    rcases h.eq_or_lt with k|k
    · simp [k]
    · exact w _ _ (by omega) k c

theorem tail_product (n h k : ℕ) (hk : 0 < k) :
    (n+1+h+k).choose k * (n+h).choose h =
      (h+k).choose k * (n+h+k).choose (h+k) +
      (n+h).choose h * (n+h+k).choose (k-1) := by
  have e := Nat.choose_mul (n:=n+h+k) (k:=h+k) (s:=k) (by omega)
  rw [show n+h+k-k=n+h by omega, show h+k-k=h by omega] at e
  rw [show n+1+h+k=n+h+k+1 by omega,show (n+h+k+1).choose k =
    (n+h+k).choose (k-1)+(n+h+k).choose k by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact Nat.choose_succ_succ _ _,add_mul,← e]
  ring
end SmithLayers
