module

public import CubicLifts.Incidences
public import CubicLifts.Raw

/-! The checker certifies opposite slopes at distinct abscissae. Its
lower bound counts field elements, without counting a sign twice. -/

@[expose] public section
namespace CubicLifts.Raw

open Finset
variable {p : ℕ} [Fact p.Prime] {a b m x y w n lo : ℕ}

def coeffs (p : ℕ) (c : ℕ × ℕ) : ZMod p × ZMod p := (c.1,c.2)

theorem hit_correct (h : hit p a b m x = true) :
    slopeEquation (coeffs p (a,b)) (-(m:ZMod p),1) x = 0 := by
  have e := congrArg (Nat.cast : ℕ → ZMod p) (beq_iff_eq.mp h)
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e
  simp only [coeffs,slopeEquation]
  linear_combination e

theorem both_signs (hp : 5 ≤ p) (hm : 0 < m) (hmp : 2*m < p)
    (hx : x < p) (hy : y < p) (hne : x ≠ y)
    (h₁ : hit p a b m x = true) (h₂ : hit p a b m y = true) :
    (m:ZMod p) ∈ useful (coeffs p (a,b)) ∧ -(m:ZMod p) ∈ useful (coeffs p (a,b)) := by
  have hv : (m:ZMod p).val = m := ZMod.val_natCast_of_lt (by omega)
  have h0 : (m:ZMod p) ≠ 0 := by intro e; rw [e,ZMod.val_zero] at hv; omega
  have hxy : (x:ZMod p) ≠ (y:ZMod p) := by
    intro e
    have t := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at t
    contradiction
  have sign (z : ZMod p) (hz : z ≠ 0) (he : z^2 = (m:ZMod p)^2) :
      z ∈ useful (coeffs p (a,b)) := by
    refine mem_filter.mpr ⟨mem_univ _,hz,(marks_iff _ _).mp ?_⟩
    have h (t : ℕ) (ht : hit p a b m t = true) : ∃ u, contact (coeffs p (a,b)) (-z,1) (t,u) := by
      apply slope_point (two_ne hp) (neg_ne_zero.mpr hz)
      have hh := hit_correct ht
      simp only [slopeEquation,neg_sq,he] at hh ⊢
      exact hh
    obtain ⟨u,hu⟩ := h x h₁
    obtain ⟨v,hv'⟩ := h y h₂
    exact ⟨(x,u),(y,v),hu,hv',hxy⟩
  exact ⟨sign _ h0 rfl,sign _ (neg_ne_zero.mpr h0) (neg_sq _)⟩

def above (s : Finset (ZMod p)) (lo : ℕ) :=
  s.filter fun z => lo < z.val ∧ lo < (-z).val

theorem add_signs (s : Finset (ZMod p)) (h : lo < m) (hm : 2*m < p)
    (h₁ : (m:ZMod p) ∈ s) (h₂ : -(m:ZMod p) ∈ s) :
    (above s m).card + 2 ≤ (above s lo).card := by
  have hv : (m:ZMod p).val = m := ZMod.val_natCast_of_lt (by omega)
  have : NeZero (m:ZMod p) := ⟨by intro e; rw [e,ZMod.val_zero] at hv; omega⟩
  have hn : (-(m:ZMod p)).val = p-m := by rw [ZMod.val_neg_of_ne_zero, hv]
  have ne : (m:ZMod p) ≠ -(m:ZMod p) := by intro e; rw [e,hn] at hv; omega
  have sub : insert (m:ZMod p) (insert (-(m:ZMod p)) (above s m)) ⊆ above s lo := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact mem_filter.mpr ⟨h₁,by omega,by omega⟩
    rcases mem_insert.mp hz' with rfl | hz''
    · rw [above,mem_filter,neg_neg]; exact ⟨h₂,by omega,by omega⟩
    obtain ⟨hz₀,hz₁,hz₂⟩ := mem_filter.mp hz''
    exact mem_filter.mpr ⟨hz₀,by omega,by omega⟩
  have hsub := card_le_card sub
  rw [card_insert_of_notMem,card_insert_of_notMem] at hsub
  · exact hsub
  · simp [above,hv]
  · simp [above,hv,ne]

theorem pairs_correct (hp : 5 ≤ p) (h : pairs p a b n lo w = true) :
    2*n ≤ (above (useful (coeffs p (a,b))) lo).card := by
  induction n generalizing lo w with
  | zero => simp
  | succ n ih =>
    simp only [pairs,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hm, hmp⟩,hx⟩,hy⟩,hne⟩,h₁⟩,h₂⟩,hw⟩ := h
    obtain ⟨hs,ht⟩ := both_signs hp (by omega) hmp hx hy hne h₁ h₂
    rw [Nat.mul_succ]
    exact (Nat.add_le_add_right (ih hw) 2).trans (add_signs _ hm hmp hs ht)

theorem entry_correct (hp : 5 ≤ p) {g i : ℕ} (h : entry p g i w = true)
    (hs : smooth (coeffs p (model p g i))) :
    2*p ≤ 43*(useful (coeffs p (model p g i))).card := by
  simp only [entry,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with hz | hw
  · have e := congrArg (Nat.cast : ℕ → ZMod p) hz
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero] at e
    exfalso
    apply hs
    simp only [coeffs]
    linear_combination e
  · have t := pairs_correct hp hw
    have h' := t.trans (card_le_card (filter_subset _ _))
    change 2*((p+42)/43) ≤ (useful (coeffs p (model p g i))).card at h'
    omega

end CubicLifts.Raw
