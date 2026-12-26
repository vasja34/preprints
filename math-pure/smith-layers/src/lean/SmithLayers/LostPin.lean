module

public import SmithLayers.TwoPins

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N]

def silent (A B C : AddSubgroup M) (p : Chain n) : Diagram A B C p N where
  x _ := 0
  y _ := 0
  w _ := 0
  xb _ _ _ := rfl
  ya _ _ _ := rfl
  xy _ _ _ := rfl
  wa _ _ _ := rfl
  wb _ _ _ := rfl
  wc _ _ _ := rfl

def diagonal : AddSubgroup (ℤ × ℤ) :=
  ((AddMonoidHom.fst ℤ ℤ)-(AddMonoidHom.snd ℤ ℤ)).ker

def horizontal := (AddMonoidHom.snd ℤ ℤ).ker
def vertical := (AddMonoidHom.fst ℤ ℤ).ker

theorem diag_domain : domain diagonal horizontal vertical = diagonal := by
  have v : horizontal ⊔ vertical = ⊤ := by
    apply top_unique
    rintro ⟨a,b⟩ _
    exact AddSubgroup.mem_sup.mpr ⟨(a,0),rfl,(0,b),rfl,by simp⟩
  rw [domain,v,inf_top_eq]

theorem diag_intersection :
    (diagonal ⊓ horizontal) ⊔ (diagonal ⊓ vertical) = ⊥ := by
  apply sup_eq_bot_iff.mpr
  constructor
  · apply bot_unique
    rintro ⟨a,b⟩ ⟨h,k⟩
    change a-b = 0 at h
    change b = 0 at k
    exact Prod.ext (show a=0 by omega) k
  apply bot_unique
  rintro ⟨a,b⟩ ⟨h,k⟩
  change a-b = 0 at h
  change a = 0 at k
  exact Prod.ext k (show b=0 by omega)

theorem failed_pin (p : Chain n) :
    (pin (silent (N:=ℤ) diagonal horizontal vertical p) 0).ker = ⊤ ∧
    (universal diagonal horizontal vertical p).x 0 (1,1) ≠ 0 := by
  constructor
  · exact top_unique (fun _ _ => rfl)
  intro h
  have s : (1,1) ∈ domain diagonal horizontal vertical := by
    rw [diag_domain]
    change (1:ℤ)-1 = 0
    decide
  have k : (⟨(1,1),s⟩ : domain diagonal horizontal vertical) ∈
      (pin (universal diagonal horizontal vertical p) 0).ker := h
  rw [initial_kernel _ _ (factor diagonal horizontal vertical p),old,diag_intersection,
    AddSubgroup.mem_addSubgroupOf,AddSubgroup.mem_bot] at k
  exact absurd (congrArg Prod.fst k) (by decide : (1:ℤ) ≠ 0)

end SmithLayers.Pins
