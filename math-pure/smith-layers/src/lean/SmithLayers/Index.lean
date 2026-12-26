module

public import SmithLayers.Torsion

@[expose] public section

noncomputable section
namespace SmithLayers.Integral
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Measure
open scoped ENNReal

variable {D B E : Type} [Fintype D] [Fintype B] [Fintype E]

def columns (M : Matrix E B ℤ) := M.mulVecLin.range.toAddSubgroup
abbrev Coker (M : Matrix E B ℤ) := (E → ℤ) ⧸ columns M
abbrev Parts (q : D → ℤ) := ∀ i : Active q, ZMod (q i.val).natAbs

def volume (q : D → ℤ) : ℕ := ∏ i : Active q, (q i.val).natAbs

omit [Fintype D] in
theorem part_ne (q : D → ℤ) (i : Active q) : NeZero (q i.val).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr i.property⟩

theorem part_finite (q : D → ℤ) : Finite (Parts q) := by
  let _ := part_ne q
  unfold Parts
  infer_instance

theorem part_card (q : D → ℤ) : Nat.card (Parts q) = volume q := by
  let _ := part_ne q
  rw [Parts, Nat.card_pi,volume]
  exact Finset.prod_congr rfl fun _ _ => (Nat.card_eq_fintype_card).trans (ZMod.card _)

def coordinatesMod (q : D → ℤ) (s : ℕ) :
    ((Active q → ℤ) × (Fin s → ℤ)) →+ (Parts q × (Fin s → ℤ)) where
  toFun z := (fun i => (z.1 i : ZMod (q i.val).natAbs),z.2)
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

omit [Fintype D] in
theorem coordinates_onto (q : D → ℤ) (s : ℕ) :
    Function.Surjective (coordinatesMod q s) := by
  intro z
  exact ⟨(fun i => (z.1 i).cast,z.2),
    Prod.ext (funext fun i => ZMod.intCast_zmod_cast _) rfl⟩

theorem residue_vanish (x a : ℤ) : (x : ZMod a.natAbs) = 0 ↔ a ∣ x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]

omit [Fintype D] in
theorem coordinates_ker (q : D → ℤ) (s : ℕ) (z : (Active q → ℤ) × (Fin s → ℤ)) :
    coordinatesMod q s z = 0 ↔ ∃ x, (scaled q x, (0 : Fin s → ℤ)) = z := by
  classical
  constructor
  · intro e
    have a (i : Active q) : q i.val ∣ z.1 i := (residue_vanish _ _).mp
      (congrFun (congrArg Prod.fst e) i)
    choose x h using a
    refine ⟨insertActive q x, Prod.ext ?_ (congrArg Prod.snd e).symm⟩
    funext i
    change q i.val * insertActive q x i.val = z.1 i
    rw [show insertActive q x i.val = x i from congrFun (insert_selected q x) i, ← h]
  rintro ⟨x,rfl⟩
  exact Prod.ext (funext fun i => (residue_vanish _ _).mpr ⟨x i.val,rfl⟩) rfl

variable {M : Matrix E B ℤ} {q : D → ℤ}

theorem Rectangular.cokernel (a : Rectangular M q) :
    Nonempty (Coker M ≃+ Parts q × (Fin (Fintype.card E - Fintype.card (Active q)) → ℤ)) := by
  obtain ⟨v,s,u,e⟩ := a
  have c := u.finrank_eq
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at c
  rw [show Fintype.card E - Fintype.card (Active q) = s by omega]
  let f := (coordinatesMod q s).comp u.toAddEquiv.toAddMonoidHom
  refine ⟨iso_quot (columns M) f ((coordinates_onto q s).comp u.surjective) ?_⟩
  intro y
  change (∃ x, M.mulVec x = y) ↔ coordinatesMod q s (u y) = 0
  rw [coordinates_ker]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := v.surjective x
    exact ⟨z,(e z).symm⟩
  rintro ⟨x,t⟩
  exact ⟨v x,u.injective ((e x).trans t)⟩

theorem Rectangular.torsion (a : Rectangular M q) :
    Nonempty (Tor (Coker M) ≃+ Parts q) := by
  let _ := part_finite q
  exact ⟨(tor_congr a.cokernel.some).trans (tor_product (Parts q) _)⟩

theorem Rectangular.index (a : Rectangular M q) :
    (columns M).relIndex (saturation (columns M)) = volume q := by
  rw [sat_index]
  exact (Nat.card_congr a.torsion.some.toEquiv).trans (part_card _)

end SmithLayers.Integral
