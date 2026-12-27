module

public import FourChannels.Grid

@[expose] public section
noncomputable section

namespace FourChannels
open Equiv Perm

abbrev Bit := Fin 2
abbrev Box := Bit × Bit × Bit

def bitLabel : Box ≃ Fin 8 :=
  (prodCongr (Equiv.refl Bit) finProdFinEquiv).trans finProdFinEquiv

theorem bit_label (a b c : Bit) : (bitLabel (a,b,c)).val = 4*a.val + 2*b.val + c.val := by
  revert a b c
  decide

def bitShift : Perm Box := successor bitLabel

def rotate : Perm Box :=
  ⟨fun x => (x.2.2,x.1,x.2.1), fun x => (x.2.1,x.2.2,x.1), fun _ => rfl, fun _ => rfl⟩

def flip : Perm Bit := swap 0 1
def first : Perm Box := prodCongr flip (Equiv.refl _)
def edge : Perm Box := swap (0,0,0) (0,0,1)

theorem cube_rotate (T : Table Bit) : Covariant (cube T) rotate := by
  intro x
  let a := T (x.map Prod.fst)
  let b := T (x.map fun w => w.2.1)
  let c := T (x.map fun w => w.2.2)
  change c * a * b = a * b * c
  ac_rfl

theorem cube_first {T : Table Bit} (h : Covariant T flip) : Covariant (cube T) first := by
  intro x
  exact congrArg (fun u => u * T (x.map fun w => w.2.1) * T (x.map fun w => w.2.2))
    (h (x.map Prod.fst))

theorem get_flip : first = bitShift ^ 4 := by
  apply Equiv.ext
  decide

theorem get_edge : edge = rotate⁻¹ * bitShift * rotate * (bitShift ^ 2)⁻¹ := by
  apply Equiv.ext
  decide

variable {W : Type} [DecidableEq W] {G : Subgroup (Perm W)}

theorem move_swap {x y : W} {p : Perm W} (hp : p ∈ G) (hs : swap x y ∈ G) :
    swap (p x) (p y) ∈ G := by
  have u := G.mul_mem (G.mul_mem hp hs) (G.inv_mem hp)
  rwa [mul_swap_eq_swap_mul, mul_inv_cancel_right] at u

theorem join_swaps {x y z : W} (h : swap x y ∈ G) (k : swap y z ∈ G) :
    swap x z ∈ G := by
  by_cases hxy : x = y
  · rwa [hxy]
  by_cases hxz : x = z
  · rw [hxz, swap_self]; exact G.one_mem
  rw [swap_comm, ← swap_mul_swap_mul_swap hxy hxz]
  exact G.mul_mem (G.mul_mem k h) k

variable {H : Subgroup (Perm Box)}

theorem bit_group (hr : rotate ∈ H) (hf : first ∈ H) (he : edge ∈ H) :
    ∀ p, p ∈ H := by
  have hs (x : Bit) : (first ^ x.val) ∈ H := H.pow_mem hf _
  have low (x y : Bit) : swap (x,y,0) (x,y,1) ∈ H := by
    let g := first ^ x.val * (rotate * first ^ y.val * rotate⁻¹)
    have hg : g ∈ H :=
      H.mul_mem (hs x) (H.mul_mem (H.mul_mem hr (hs y)) (H.inv_mem hr))
    have h0 : g (0,0,0) = (x,y,0) := by fin_cases x <;> fin_cases y <;> rfl
    have h1 : g (0,0,1) = (x,y,1) := by fin_cases x <;> fin_cases y <;> rfl
    rw [← h0, ← h1]
    exact move_swap hg he
  have high (y z : Bit) : swap (0,y,z) (1,y,z) ∈ H := move_swap hr (low y z)
  have mid (x z : Bit) : swap (x,0,z) (x,1,z) ∈ H := move_swap hr (high z x)
  have connect (f : Bit → Box) (e : swap (f 0) (f 1) ∈ H) (i j : Bit) :
      swap (f i) (f j) ∈ H := by
    fin_cases i <;> fin_cases j
    · rw [swap_self]; exact H.one_mem
    · exact e
    · rw [swap_comm]; exact e
    · rw [swap_self]; exact H.one_mem
  have hall (u v : Box) : swap u v ∈ H := by
    obtain ⟨a,b,c⟩ := u
    obtain ⟨i,j,k⟩ := v
    exact join_swaps (connect (fun z => (z,b,c)) (high b c) a i)
      (join_swaps (connect (fun z => (i,z,c)) (mid i c) b j)
        (connect (fun z => (i,j,z)) (low i j) c k))
  intro p
  exact p.swap_induction_on H.one_mem fun _ x y _ ih => H.mul_mem (hall x y) ih

theorem bit_covers (hc : bitShift ∈ H) (hr : rotate ∈ H) : Covers H := by
  apply covers_of_all
  apply bit_group hr
  · rw [get_flip]
    exact H.pow_mem hc _
  · rw [get_edge]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hr) hc) hr) (H.inv_mem (H.pow_mem hc _))

end FourChannels
