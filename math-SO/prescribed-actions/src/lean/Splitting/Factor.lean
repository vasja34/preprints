import Std

namespace Splitting.Factor

-- All identities are tested at a free integer y. Denominators are cleared first.
def relation (y e t : Int) := y*t+(y-1)*e

theorem recursive_slot (y t u : Int) :
    y + y*u - 1 - y*(u-t) = y*(1+t) - 1 := by grind

theorem inserted (y e t u w : Int) :
    relation y e (t + w*(y*(e+u)-e)) =
      relation y e t + y*w*relation y e u := by
  unfold relation
  grind

theorem comb_switch (y : Int) :
    y+2*y^3-3*y^2 = y*(1-y)*(1-2*y) := by grind

def weight (y : Int) (slots : List Nat) : Int :=
  (slots.map (fun depth => y^depth)).sum

theorem weight_mass (slots : List Nat) :
    weight 1 slots = slots.length := by
  induction slots with
  | nil => rfl
  | cons a s ih => simp [weight, Int.one_pow] at ih ⊢; omega

structure Stage where
  digit : List Nat
  arm : List Nat

def expand (y e t : Int) : List Stage → Int
  | [] => t
  | r :: rs => t + weight y r.digit * (y*(e+t)-e) +
                    weight y r.arm * (y*(e+expand y e t rs)-e)

def factor (y : Int) : List Stage → Int
  | [] => 1
  | r :: rs => 1 + y * weight y r.digit + y * weight y r.arm * factor y rs

def copies : List Stage → Nat
  | [] => 1
  | r :: rs => 1 + r.digit.length + r.arm.length * copies rs

theorem block_factor (y e t : Int) (rs : List Stage) :
    relation y e (expand y e t rs) = factor y rs * relation y e t := by
  induction rs with
  | nil => simp [expand, factor]
  | cons r rs ih =>
    rw [expand, factor]
    unfold relation at *
    grind

theorem factor_mass (rs : List Stage) : factor 1 rs = copies rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [factor, copies, weight_mass, ih]

theorem template_total (rs : List Stage) (e t : Int) :
    expand 1 e t rs = (copies rs : Int) * t := by
  simpa [relation, factor_mass] using block_factor 1 e t rs

theorem first_arm_empty (d : List Nat) (rs : List Stage) :
    copies (⟨d, []⟩ :: rs) = 1 + d.length := by simp [copies]

theorem inverse_frame (q : Int) : q*q-(q+1)*(q-1)=1 := by grind

theorem right_normalization (a b q : Int) :
    (a*q+b*(q-1))*q-(a*(q+1)+b*q)*(q-1) = a ∧
    -(a*q+b*(q-1))*(q+1)+(a*(q+1)+b*q)*q = b := by grind

theorem index_product (k s h : Nat) : (k*s)*(k*s*h) = k^2*s^2*h := by grind

theorem stages (b : Nat) (hb : 2 ≤ b) (k : Nat) (hk : 0<k) :
    ∃ rs : List Stage, copies rs = k ∧
      ∀ r ∈ rs, r.digit.length < b ∧ (r.arm.length = 0 ∨ r.arm.length = b) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let x := (k-1) / b
    let d := (k-1) % b
    have hb' : 0 < b := by omega
    have hd : d < b := Nat.mod_lt _ hb'
    have hx : x < k := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hn : 1+d+b*x=k := by
      dsimp [d,x]
      have := Nat.div_add_mod (k-1) b
      omega
    by_cases h : x = 0
    · refine ⟨[⟨List.replicate d 2,[]⟩],?_,?_⟩
      · simpa [h,copies] using hn
      · simp [hd]
    · obtain ⟨tail,ht,hu⟩ := ih x hx (Nat.pos_of_ne_zero h)
      refine ⟨⟨List.replicate d 2,List.replicate b 2⟩ :: tail,?_,?_⟩
      · simpa [copies,ht] using hn
      · simp [hd]
        simpa using hu

end Splitting.Factor
