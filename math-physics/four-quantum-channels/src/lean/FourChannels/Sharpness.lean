module

public import FourChannels.Devices

@[expose] public section
noncomputable section

namespace FourChannels
open Equiv Kind

def coin : Table Bit := mix (standard Bit identity) (relabel flip)

theorem coin_channel : Channel coin := mix_channel (standard_channel _) (relabel_channel _)

def balanced (x : Quad Bit) : Prop := x.a = x.i ↔ x.b = x.j

instance balancedDec (x : Quad Bit) : Decidable (balanced x) := by unfold balanced; infer_instance

theorem coin_formula (x : Quad Bit) : coin x = if balanced x then 1/2 else 0 := by
  obtain ⟨a,b,i,j⟩ := x
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [coin,mix,standard,relabel,flip,balanced,swap_apply_def]

theorem coin_power (k : ℕ) (x : Quad (Word Bit k)) :
    power coin k x = if ∀ l, balanced (x.map fun w => w l) then (1/2 : ℂ)^k else 0 := by
  simp only [power,coin_formula]
  rw [product_indicator]

def pairing {W : Type} (x : Quad W) : Prop :=
  Apart x ∨ (x.a = x.b ∧ x.i = x.j) ∨ (x.a = x.i ∧ x.b = x.j) ∨ (x.a = x.j ∧ x.b = x.i)

instance pairingDec {W : Type} [DecidableEq W] (x : Quad W) : Decidable (pairing x) := by
  unfold pairing Apart
  infer_instance

theorem pair_test : ∀ x : Quad (Bit × Bit),
    (balanced (x.map Prod.fst) ∧ balanced (x.map Prod.snd)) ↔ pairing x := by
  have four : ∀ a b i j : Bit × Bit,
      (balanced ((Quad.mk a b i j).map Prod.fst) ∧ balanced ((Quad.mk a b i j).map Prod.snd)) ↔
        pairing (Quad.mk a b i j) := by decide
  exact fun x => four x.a x.b x.i x.j

theorem coin_square (x : Quad (Bit × Bit)) :
    square coin x = if pairing x then 1/4 else 0 := by
  rw [square, coin_formula, coin_formula]
  have h := pair_test x
  split_ifs <;> norm_num <;> grind

theorem coin_two : ∀ p, Covariant (power coin 2) p := by
  intro p x
  rw [power_two,power_two,coin_square,coin_square]
  simp only [pairing,Apart,Quad.map,Equiv.apply_eq_iff_eq,Ne]

theorem coin_one : ∀ p, Covariant (power coin 1) p := by
  apply one_copy
  intro p x
  rw [coin_formula,coin_formula]
  simp [balanced,Quad.map]

/-- On the dial these four indices are 0, 1, 2 and 3. -/
def missed : Quad Box := ⟨(0,0,0),(0,0,1),(0,1,0),(0,1,1)⟩

theorem coin_failure : cube coin missed = 1/8 ∧ cube coin (missed.map bitShift) = 0 := by
  have good : balanced (missed.map Prod.fst) ∧
      balanced (missed.map fun w => w.2.1) ∧ balanced (missed.map fun w => w.2.2) := by decide
  have bad : ¬ balanced ((missed.map bitShift).map Prod.fst) := by decide
  constructor
  · rw [cube,coin_formula,coin_formula,coin_formula,ite_eq_left good.1,ite_eq_left good.2.1,
      ite_eq_left good.2.2]
    norm_num
  · rw [cube,coin_formula,ite_eq_right bad,zero_mul,zero_mul]

theorem coin_not_listed : ¬ Listed coin := by
  intro hl
  have h := (cyclic_iff_four (le_refl 2) coin_channel).mpr hl
  have e := tick_cube.mp (Covariant.exact h) missed
  rw [coin_failure.1,coin_failure.2] at e
  norm_num at e

theorem depth_sharp (d : ℕ) (hd : 2 ≤ d) :
    ∃ T : Table (Fin d), Channel T ∧ ¬ Listed T ∧
      ∀ k, 0 < k → k < depth d → ∀ p, Covariant (power T k) p := by
  by_cases h : d = 2
  · subst d
    refine ⟨coin,coin_channel,coin_not_listed,?_⟩
    intro k hk hv
    change k < 3 at hv
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact coin_one
    · exact coin_two
  · let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    obtain ⟨h₁,h₂,h₃⟩ := one_obstruction (D := Fin d)
    refine ⟨_,h₁,h₃,?_⟩
    intro k hk hv
    simp [depth,h] at hv
    have he : k = 1 := by omega
    rwa [he]

theorem excluded_prepare (z : Bit) : ¬ Listed (prepare z) := by
  rintro ⟨e,h⟩
  have h₀ := congrFun h (.const (flip z))
  fin_cases z <;> cases e <;> norm_num [prepare,standard,Quad.const,Quad.diag,flip,Bit] at h₀

theorem excluded_flip : ¬ Listed (relabel flip) := by
  rintro ⟨e,h⟩
  have h₀ := congrFun h (.const 0)
  cases e <;> norm_num [relabel,standard,Quad.const,Quad.diag,flip,Bit] at h₀

theorem sole_swap (k : ℕ) (x y : Word Bit k) :
    ∃ T : Table Bit, Channel T ∧ ¬ Listed T ∧ Covariant (power T k) (swap x y) := by
  let z (a : Bit) : Word Bit k := fun _ => a
  by_cases fixed : ∃ a, swap x y (z a) = z a
  · obtain ⟨a,ha⟩ := fixed
    refine ⟨prepare a,prepare_channel a,excluded_prepare a,?_⟩
    rw [prepare_power]
    exact prepare_fixed ha
  · push Not at fixed
    have hz (a : Bit) : z a = x ∨ z a = y := by
      by_contra! e
      exact fixed a (swap_apply_of_ne_of_ne e.1 e.2)
    by_cases h : z 0 = z 1
    · by_cases h0 : k = 0
      · subst k
        exact False.elim (fixed 0 (Subsingleton.elim _ _))
      · have e := congrFun h ⟨0,by omega⟩
        exact False.elim ((by decide : (0 : Bit) ≠ 1) e)
    have eq : swap x y = swap (z 0) (z 1) := by
      have e := hz 0
      have f := hz 1
      rcases e with e | e <;> rcases f with f | f
      · exact False.elim (h (e.trans f.symm))
      · rw [e,f]
      · rw [e,f,swap_comm]
      · exact False.elim (h (e.trans f.symm))
    refine ⟨relabel flip,relabel_channel flip,excluded_flip,?_⟩
    rw [relabel_power,eq]
    apply relabel_commute
    rw [mul_swap_eq_swap_mul]
    have e : applyAll flip k (z 0) = z 1 := by funext i; rfl
    have f : applyAll flip k (z 1) = z 0 := by funext i; rfl
    rw [e,f,swap_comm]

end FourChannels
