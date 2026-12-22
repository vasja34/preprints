module

public import CubicLifts.Taylor
public import CubicLifts.Residues

/-! Contacts for arbitrary polynomial families. A direction is fixed
when comparing two coefficient lifts. -/
@[expose] public section
namespace CubicLifts.Family
open Finset Polynomial
variable {R K : Type} [CommRing R] [Field K] {ρ : R →+* K}

noncomputable def line (f : R[X]) (m t : R) := f - (C m * X + C t)^2

theorem line_map (ρ : R →+* K) (f : R[X]) (m t : R) :
    (line f m t).map ρ = line (f.map ρ) (ρ m) (ρ t) := by simp [line]

theorem line_eval (f : R[X]) (m t x : R) :
    (line f m t).eval x = f.eval x - (m*x+t)^2 := by simp [line]

theorem line_prime (f : R[X]) (m t x : R) :
    (derivative (line f m t)).eval x = (derivative f).eval x - 2*m*(m*x+t) := by
  simp [line,derivative_pow,derivative_mul]
  ring

def critical (f : R[X]) (m x t : R) : Prop :=
  (line f m t).eval x = 0 ∧ (derivative (line f m t)).eval x = 0

structure Good (f : K[X]) (m : K) : Prop where
  transverse : ∀ x t, critical f m x t → -2*(m*x+t) ≠ 0
  second : ∀ x t, critical f m x t → (derivative (derivative (line f m t))).eval x ≠ 0
  unique : ∀ x y t, critical f m x t → critical f m y t → x = y

theorem lift [Finite R] (hr : LocalMap ρ) {f : R[X]} {m : R} {a b : K}
    (hg : Good (f.map ρ) (ρ m)) (ha : critical (f.map ρ) (ρ m) a b) :
    ∃! Z : R × R, (ρ Z.1 = a ∧ ρ Z.2 = b) ∧ critical f m Z.1 Z.2 := by
  let g (Z : R × R) := ((line f m Z.2).eval Z.1, (derivative (line f m Z.2)).eval Z.1)
  have h := pair_zero hr (a,b) g (by
    intro Z hZ
    obtain ⟨hx,ht⟩ := Prod.mk.inj hZ
    exact Prod.ext (by
      change ρ ((line f m Z.2).eval Z.1) = 0
      rw [at_residue ρ _ hx,line_map,ht,ha.1]) (by
      change ρ ((derivative (line f m Z.2)).eval Z.1) = 0
      rw [at_residue ρ _ hx,← derivative_map,line_map,ht,ha.2])) (by
    rintro ⟨x,t⟩ ⟨y,s⟩ h₁ h₂ he
    have hx : ρ x = a := congrArg Prod.fst h₁
    have ht : ρ t = b := congrArg Prod.snd h₁
    have hy : ρ y = a := congrArg Prod.fst h₂
    have hs : ρ s = b := congrArg Prod.snd h₂
    have e₁ : (line f m t).eval x = (line f m s).eval y := congrArg Prod.fst he
    have e₂ : (derivative (line f m t)).eval x =
        (derivative (line f m s)).eval y := congrArg Prod.snd he
    obtain ⟨w,hw,ew⟩ := difference (line f m t) hx hy
    obtain ⟨v,hv,ev⟩ := difference (derivative (line f m t)) hx hy
    rw [line_map,ht,ha.2] at ew
    rw [← derivative_map,line_map,ht] at ev
    have hu : IsUnit (w*(-2*m) - (-(2*m*y+t+s))*v) := by
      apply hr.unit
      rw [map_sub,map_mul,ew,zero_mul,map_mul,map_neg,map_add,map_add,map_mul,map_mul,
        map_ofNat,hy,ht,hs,ev,zero_sub,neg_mul,neg_neg]
      apply mul_ne_zero _ (hg.second _ _ ha)
      convert neg_ne_zero.mpr (hg.transverse _ _ ha) using 1
      ring
    have h₃ : w*(x-y) + (-(2*m*y+t+s))*(t-s) = 0 := by
      rw [line_eval,line_eval] at hw e₁
      linear_combination e₁ - hw
    have h₄ : v*(x-y) + (-2*m)*(t-s) = 0 := by
      rw [line_prime,line_prime] at hv e₂
      linear_combination e₂ - hv
    obtain ⟨h₅,h₆⟩ := linear_unique hu h₃ h₄
    exact Prod.ext (sub_eq_zero.mp h₅) (sub_eq_zero.mp h₆))
  simpa only [pairMap,Prod.mk.injEq,g,Prod.mk_eq_zero,critical] using h

variable [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]

noncomputable def counts (f : R[X]) (m t : R) := #{x : R | (line f m t).eval x = 0}

theorem split (ρ : R →+* K) (f : R[X]) (m t : R) :
    counts f m t = ∑ a, localCount ρ (line f m t) a := by
  have h := card_eq_sum_card_fiberwise (s := univ.filter (fun x : R => (line f m t).eval x = 0))
    (f := ρ) (fun _ _ => mem_univ _)
  simpa only [counts,localCount,filter_filter,and_comm] using h

omit [Fintype K] in
theorem off (hr : LocalMap ρ) {f g : R[X]} {a : K} (he : f.map ρ = g.map ρ)
    (hn : ¬ ((f.map ρ).eval a = 0 ∧ (derivative (f.map ρ)).eval a = 0)) :
    localCount ρ f a = localCount ρ g a := by
  by_cases h : (f.map ρ).eval a = 0
  · have hd : (derivative (f.map ρ)).eval a ≠ 0 := fun h' => hn ⟨h,h'⟩
    have aux (q : R[X]) (hq : q.map ρ = f.map ρ) : localCount ρ q a = 1 := by
      obtain ⟨u,hu,h'⟩ := simple hr q (by rw [hq,h]) (by rw [hq];exact hd)
      apply card_eq_one.mpr
      refine ⟨u,?_⟩
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨h' x,fun e => e.symm ▸ hu⟩
    rw [aux f rfl,aux g he.symm]
  · have aux (q : R[X]) (hq : q.map ρ = f.map ρ) : localCount ρ q a = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,hx',e⟩ := mem_filter.mp hx
      exact h (by rw [← hq,← at_residue ρ _ hx',e,map_zero])
    rw [aux f rfl,aux g he.symm]

theorem parity (hr : LocalMap ρ) (h₂ : (2:K) ≠ 0) {f : R[X]} {m z w : R} {a b : K}
    (hg : Good (f.map ρ) (ρ m)) (ha : critical (f.map ρ) (ρ m) a b)
    (hz : ρ z = a) (hw : ρ w = b) (hc : critical f m z w) :
    ∃ c : ZMod 2, ∀ t, ρ t = b → (counts f m t : ZMod 2) =
      c + if w = t then 1 else 0 := by
  let s := univ.erase a
  refine ⟨↑(∑ y ∈ s, localCount ρ (line f m w) y), ?_⟩
  intro t ht
  have e : ∑ y ∈ s, localCount ρ (line f m t) y =
      ∑ y ∈ s, localCount ρ (line f m w) y := by
    apply sum_congr rfl
    intro y hy
    apply off hr (by rw [line_map,line_map,ht,hw])
    rw [line_map,ht]
    exact fun h => (mem_erase.mp hy).1 (hg.unique _ _ _ h ha)
  rw [split ρ,← sum_erase_add _ _ (mem_univ a),e,Nat.cast_add,
    parity_local hr h₂ _ (by rw [line_map,ht,ha.1]) (by rw [line_map,ht,ha.2])
      (by rw [line_map,ht];exact hg.second _ _ ha)]
  congr 1
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨x,hx,hx'⟩
    exact congrArg Prod.snd ((lift hr hg ha).unique (y₁ := (z,w)) (y₂ := (x,t))
      ⟨⟨hz,hw⟩,hc⟩ ⟨⟨hx,ht⟩,hx'⟩)
  · intro h
    subst t
    exact ⟨z,hz,hc⟩

end CubicLifts.Family
