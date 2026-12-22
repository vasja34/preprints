module

public import CubicLifts.Squares
public import CubicLifts.Parameters

/-! A transverse vector measures changes in height. The local square
coefficient can be fixed from the reduction before any observation. -/

@[expose] public section
namespace CubicLifts
open Finset
variable {R K : Type} [CommRing R] [Field K] {ρ : R →+* K}

theorem transversal {d : R × R} (hd : primitive d) : ∃ L, phase d L = 1 := by
  rcases hd with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact ⟨(↑u⁻¹,0),by simp [phase,← hu]⟩
  · exact ⟨(0,↑u⁻¹),by simp [phase,← hu]⟩

def offset (X L : R × R) (δ : R) := (X.1 + δ*L.1,X.2 + δ*L.2)

def transverse (c L X : R × R) (δ : R) :=
  2*X.2*L.2+δ*L.2^2 - ((3*X.1^2+c.1)*L.1 + 3*δ*X.1*L.1^2 + δ^2*L.1^3)

theorem transverse_ne (h₂ : (2:K) ≠ 0) {c d L P : K × K} (hs : smooth c)
    (hL : phase d L = 1) (h : contact c d P) : transverse c L P 0 ≠ 0 := by
  intro ht
  obtain ⟨hf,hj⟩ := h
  unfold phase at hL
  unfold jet at hj
  unfold transverse at ht
  have hy : P.2 = 0 := by
    apply mul_left_cancel₀ h₂
    linear_combination d.2*ht + L.1*hj - 2*P.2*hL
  apply no_singularity hs hf hy
  linear_combination -d.1*ht + L.2*hj - (3*P.1^2+c.1)*hL

theorem transverse_diff (c d L X : R × R) (δ : R) :
    HasDifference (fun z => transverse c L (slide d X z) δ) := by
  intro x y
  refine ⟨-2*d.1*L.2 - 3*d.2*(2*X.1+d.2*(x+y))*L.1 - 3*δ*d.2*L.1^2,?_⟩
  simp only [transverse,slide]; ring

theorem along (d L X : R × R) (δ z : R) :
    phase d (offset (slide d X z) L δ) = phase d X + δ*phase d L := by
  simp only [phase,offset,slide]; ring

theorem along_cubic {c d X : R × R} (h : contact c d X) (L : R × R) (δ z : R) :
    cubic c (offset (slide d X z) L δ) =
      z^2*(bend d X+d.2^3*z) - δ*transverse c L (slide d X z) δ := by
  have h' := cubic_slide c d X z
  rw [h.1,h.2] at h'
  simp only [cubic,offset,transverse] at h' ⊢
  linear_combination h'

theorem map_transverse (ρ : R →+* K) (c d L X : R × R) {δ z : R} (hδ : ρ δ = 0)
    (hz : ρ z = 0) :
    ρ (transverse c L (slide d X z) δ) =
      transverse (pairMap ρ c) (pairMap ρ L) (pairMap ρ X) 0 := by
  simp [transverse,slide,map_ofNat,hδ,hz]

variable [Fintype R] [DecidableEq R] [DecidableEq K]

theorem along_count (ρ : R →+* K) {c d L X : R × R} (hd : primitive d) (hL : phase d L = 1)
    (h : contact c d X) {δ : R} (hδ : ρ δ = 0) :
    (part ρ c d (phase d X + δ) (pairMap ρ X)).card =
      #{z : R | ρ z = 0 ∧ z^2*(bend d X+d.2^3*z) = δ*transverse c L (slide d X z) δ} := by
  symm
  refine card_bij (fun z _ => offset (slide d X z) L δ) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz',he⟩ := (mem_filter.mp hz).2
    rw [mem_part,along,along_cubic h,hL,mul_one,he,sub_self]
    simp [offset,pairMap,hδ,slide,hz']
  · intro z _ w _ e
    apply slide_inj hd X
    exact Prod.ext (add_right_cancel (congrArg Prod.fst e)) (add_right_cancel (congrArg Prod.snd e))
  · intro Y hy
    obtain ⟨⟨hf,ht⟩,hp⟩ := mem_part.mp hy
    have he : phase d X = phase d (offset Y L (-δ)) := by
      have e := along d L Y (-δ) 0
      rw [slide_zero,hL,ht] at e
      rw [e]; ring
    obtain ⟨z,hz⟩ := phase_param hd he
    have hx : offset (slide d X z) L δ = Y := by rw [hz]; ext <;> simp [offset]
    have hr : ρ z = 0 := by
      apply slide_inj (prim_reduce ρ hd) (pairMap ρ X)
      rw [slide_zero]
      have h' := congrArg (pairMap ρ) hz
      simpa [pairMap,slide,offset,hδ] using h'.trans (show
        pairMap ρ (offset Y L (-δ)) = pairMap ρ X by
          simpa [pairMap,offset,hδ] using hp)
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,hr,?_⟩,hx⟩
    exact sub_eq_zero.mp ((along_cubic h L δ z).symm.trans (hx ▸ hf))

theorem normal_count (hr : LocalMap ρ) (h₂ : (2:K) ≠ 0) {c d L X : R × R}
    (hs : smooth (pairMap ρ c)) (hd : primitive d) (hL : phase d L = 1)
    (h : contact c d X) (ho : ordinary (pairMap ρ c) (pairMap ρ d) (pairMap ρ X))
    {u : R} (hu : ρ u = transverse (pairMap ρ c) (pairMap ρ L) (pairMap ρ X) 0 /
      bend (pairMap ρ d) (pairMap ρ X)) {δ : R} (hδ : ρ δ = 0) :
    (part ρ c d (phase d X+δ) (pairMap ρ X)).card = squareCount (u*δ) := by
  have hn := transverse_ne h₂ hs (show phase (pairMap ρ d) (pairMap ρ L) = 1 by
    rw [← map_phase,hL,map_one]) ho.1
  rw [along_count ρ hd hL h hδ]
  refine straighten hr h₂ ?_ (transverse_diff c d L X δ) hδ (by
    rw [hu]; exact div_ne_zero hn ho.2) ?_
  · intro x y; exact ⟨d.2^3,by ring⟩
  · intro x hx
    rw [map_transverse ρ c d L X hδ hx,map_mul,hu,map_add,map_mul,hx,mul_zero,add_zero,map_bend]
    exact ⟨div_mul_cancel₀ _ ho.2,hn⟩

end CubicLifts
