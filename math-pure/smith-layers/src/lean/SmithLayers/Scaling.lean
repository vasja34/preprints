module

public import SmithLayers.TwoPins
public import SmithLayers.FibreCount

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] (m : ℕ)

def mod_product : Mod (M × N) m ≃+ (Mod M m × Mod N m) := by
  let f := (modMap M m).prodMap (modMap N m)
  refine iso_quot _ f ?_ ?_
  · rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples M m) x
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples N m) y
    exact ⟨(a,b),rfl⟩
  rintro ⟨x,y⟩
  change (∃ a : M × N, m • a = (x,y)) ↔ (modMap M m x,modMap N m y) = (0,0)
  rw [Prod.mk.injEq,mod_zero,mod_zero]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    exact ⟨⟨a,congrArg Prod.fst e⟩,⟨b,congrArg Prod.snd e⟩⟩
  rintro ⟨⟨a,rfl⟩,b,rfl⟩
  exact ⟨(a,b),rfl⟩

def mod_pi {I : Type} (P : I → Type) [∀ i, AddCommGroup (P i)] :
    Mod (∀ i, P i) m ≃+ (∀ i, Mod (P i) m) := by
  let f : (∀ i, P i) →+ (∀ i, Mod (P i) m) :=
    AddMonoidHom.mk' (fun z i => modMap (P i) m (z i)) (by intro x y;ext i;exact map_add _ _ _)
  refine iso_quot _ f ?_ ?_
  · intro z
    choose x h using fun i => QuotientAddGroup.mk'_surjective (multiples (P i) m) (z i)
    exact ⟨x,funext h⟩
  intro z
  constructor
  · rintro ⟨x,rfl⟩
    exact funext fun i => (mod_zero _ _).mpr ⟨x i,rfl⟩
  intro h
  choose y e using fun i => (mod_zero (z i) m).mp (congrFun h i)
  exact ⟨y,funext e⟩

theorem mod_integer : Nat.card (Mod ℤ m) = m := by
  have h : multiples ℤ m = AddSubgroup.zmultiples (m:ℤ) := by
    ext x
    change (∃ y : ℤ, m • y = x) ↔ _
    simp [AddSubgroup.mem_zmultiples_iff,mul_comm]
  unfold Mod
  rw [h,Nat.card_congr (Int.quotientZMultiplesNatEquivZMod m).toEquiv,Nat.card_zmod]

theorem mod_finite (M : Type) [AddCommGroup M] [Finite M] :
    Nat.card (Mod M m) = Nat.card ↥(nsmulAddMonoidHom (α:=M) m).ker := by
  let f : M →+ M := nsmulAddMonoidHom m
  change f.range.index = Nat.card ↥f.ker
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=f.range))
  rw [f.range.index_mul_card,← AddSubgroup.index_ker f,f.ker.card_mul_index]

theorem mod_cyclic (q : ℕ) [NeZero q] :
    Nat.card (Mod (ZMod q) m) = m.gcd q := by
  rw [mod_finite,IsAddCyclic.card_nsmulAddMonoidHom_ker,Nat.card_zmod,Nat.gcd_comm]

theorem mod_free (I : Type) [Fintype I] :
    Nat.card (Mod (I → ℤ) m) = m^Fintype.card I := by
  rw [Nat.card_congr (mod_pi m (fun _ : I => ℤ)).toEquiv,Nat.card_pi]
  simp [mod_integer]

theorem mod_parts {I : Type} [Fintype I] (q : I → ℕ) (h : ∀ i, q i ≠ 0) :
    Nat.card (Mod (∀ i, ZMod (q i)) m) = ∏ i, m.gcd (q i) := by
  let _ : ∀ i, NeZero (q i) := fun i => ⟨h i⟩
  rw [Nat.card_congr (mod_pi m (fun i => ZMod (q i))).toEquiv,Nat.card_pi]
  simp only [mod_cyclic]

end SmithLayers.Pins
