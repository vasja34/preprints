module

public import CubicLifts.WitnessSound

/-! From a table to all short equations. The certificate lists powers
covering every nonzero residue. On the two axes the exponents are reduced
modulo four and six. Off the axes only their parities are needed. -/

@[expose] public section
namespace CubicLifts.Raw
open Finset

variable {p : ℕ} [Fact p.Prime] {g t n : ℕ}

def scale (s : ZMod p) (c : ZMod p × ZMod p) := (s^4*c.1,s^6*c.2)
def pointScale (s : ZMod p) (P : ZMod p × ZMod p) := (s^2*P.1,s^3*P.2)

theorem scale_smooth {s : ZMod p} {c : ZMod p × ZMod p} (h : smooth (scale s c)) :
    smooth c := by
  intro e
  apply h
  simp only [scale]
  linear_combination s^12*e

theorem scale_useful {s : ZMod p} (hs : s ≠ 0) (c : ZMod p × ZMod p) :
    (useful c).card ≤ (useful (scale s c)).card := by
  refine card_le_card_of_injOn (s*·) ?_ (fun _ _ _ _ e => mul_left_cancel₀ hs e)
  intro m hm
  obtain ⟨hm',h⟩ := (mem_filter.mp hm).2
  obtain ⟨P,Q,hP,hQ,hne⟩ := (marks_iff _ _).mpr h
  have grow (Z) (hc : contact c (-m,1) Z) :
      contact (scale s c) (-(s*m),1) (pointScale s Z) := by
    obtain ⟨hf,hj⟩ := hc
    constructor
    · simp only [scale,pointScale,cubic] at hf ⊢
      linear_combination s^6*hf
    · simp only [scale,pointScale,jet] at hj ⊢
      linear_combination s^4*hj
  exact mem_filter.mpr ⟨mem_univ _,mul_ne_zero hs hm',(marks_iff _ _).mp
    ⟨_,_,grow _ hP,grow _ hQ,fun e => hne (mul_left_cancel₀ (pow_ne_zero 2 hs) e)⟩⟩

theorem powers_correct (h : powers p g n t = true) (k : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    ∃ i : ℕ, (g:ZMod p)^i = k := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [powers,Bool.and_eq_true,beq_iff_eq] at h
    by_cases he : k = n+1
    · refine ⟨t%512,?_⟩
      have e := congrArg (Nat.cast : ℕ → ZMod p) h.1
      rwa [ZMod.natCast_mod,Nat.cast_pow,← he] at e
    · exact ih h.2 (by omega)

theorem represents (h : powers p g (p-1) t = true) {r : ZMod p} (hr : r ≠ 0)
    (d : ℕ) (hd : 0 < d) : ∃ s : ZMod p, s ≠ 0 ∧ ∃ i : ℕ, i < d ∧ r = s^d * (g:ZMod p)^i := by
  have hk : 0 < r.val := Nat.pos_of_ne_zero (fun e => hr ((ZMod.val_eq_zero r).mp e))
  obtain ⟨u,hu⟩ := powers_correct h r.val hk (by have := r.val_lt; omega)
  rw [ZMod.natCast_zmod_val] at hu
  have e : r = ((g:ZMod p)^(u/d))^d * (g:ZMod p)^(u%d) := by
    rw [← pow_mul,← pow_add,Nat.div_add_mod' u d,hu]
  refine ⟨_,?_,u%d,Nat.mod_lt _ hd,e⟩
  intro hz
  rw [hz,zero_pow (by omega),zero_mul] at e
  contradiction

theorem representative (h : powers p g (p-1) t = true) (c : ZMod p × ZMod p)
    (hs : smooth c) :
    ∃ i < 2*p+10, ∃ s : ZMod p, s ≠ 0 ∧ c = scale s (coeffs p (model p g i)) := by
  obtain ⟨a,b⟩ := c
  change 4*a^3+27*b^2 ≠ 0 at hs
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro e; apply hs; rw [ha,e]; ring
    obtain ⟨s,hs',i,hi,e⟩ := represents h hb 6 (by decide)
    refine ⟨2*p+4+i,by omega,s,hs',?_⟩
    rw [model,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
    simp [scale,coeffs,e,ha]
  by_cases hb : b = 0
  · obtain ⟨s,hs',i,hi,e⟩ := represents h ha 4 (by decide)
    refine ⟨2*p+i,by omega,s,hs',?_⟩
    rw [model,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    simp [scale,coeffs,e,hb]
  let k := a^3/b^2
  obtain ⟨s,hs',i,hi,e⟩ := represents h (div_ne_zero hb ha) 2 (by decide)
  have hkp := k.val_lt
  refine ⟨2*k.val+i,by omega,s,hs',?_⟩
  rw [model,ite_eq_left (by omega),show (2*k.val+i)%2 = i by omega,
    show (2*k.val+i)/2 = k.val by omega]
  simp only [scale, coeffs,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,Prod.mk.injEq]
  constructor
  · calc
      a = (b/a)^2*k := by unfold k; field_simp
      _ = _ := by rw [e]; ring
  · calc
      b = (b/a)^3*k := by unfold k; field_simp
      _ = _ := by rw [e]; ring

omit [Fact p.Prime] in
theorem rows_correct {ws : List ℕ} {i : ℕ} (h : rows p g i ws = true) (j : ℕ)
    (lo : i ≤ j) (hi : j < i + ws.length) : ∃ w, entry p g j w = true := by
  induction ws generalizing i with
  | nil => simp at hi; omega
  | cons w ws ih =>
    rw [rows,Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    by_cases e : i = j
    · exact ⟨w,e ▸ h.1⟩
    exact ih h.2 (by omega) (by omega)

theorem covered_density (hp : 5 ≤ p) (hc : covered p)
    {c : ZMod p × ZMod p} (hs : smooth c) : 2*p ≤ 43*(useful c).card := by
  obtain ⟨g,t,ws,hh⟩ := hc
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
  obtain ⟨i,hi,s,hs',e⟩ := representative hh.1.2 c hs
  obtain ⟨w,hw⟩ := rows_correct hh.2 i (by omega) (by omega)
  rw [e] at hs ⊢
  exact (entry_correct hp hw (scale_smooth hs)).trans (Nat.mul_le_mul_left _ (scale_useful hs' _))

end CubicLifts.Raw
