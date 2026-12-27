module

public import SmithEntropy.Index

@[expose] public section
noncomputable section

/-! Two ways to pass from the new integral denominator to the larger saturated term. -/

namespace SmithEntropy.Index

open AddSubgroup Function
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem square (S T H : AddSubgroup X) (f : Y →+ X) (L : AddSubgroup Y)
    (h : L.map f ≤ H) (ht : S ⊔ f.range ≤ T) :
    ((S ⊓ H) ⊔ L.map f).relIndex (T ⊓ H) * H.relIndex T =
      (H.relIndex S * (S.comap f ⊔ L).index) * (S ⊔ f.range).relIndex T := by
  have up : L.map f ≤ f.range := by rw [AddMonoidHom.range_eq_map]; exact map_mono le_top
  let A := (S ⊓ H) ⊔ L.map f
  have ab : A ≤ S ⊔ L.map f := sup_le_sup inf_le_left le_rfl
  have bc : S ⊔ L.map f ≤ S ⊔ f.range := sup_le_sup le_rfl up
  have ac : A ≤ T ⊓ H :=
    le_inf (ab.trans (bc.trans ht)) (sup_le inf_le_right h)
  have i : A.relIndex (S ⊔ L.map f) = H.relIndex S := by
    rw [show A.relIndex (S ⊔ L.map f) = (S ⊓ H).relIndex S from
      enlarge inf_le_left (inf_le_inf le_rfl h),inf_relIndex_left]
  have j : A.relIndex (S ⊔ f.range) = H.relIndex S * (S.comap f ⊔ L).index := by
    rw [← relIndex_mul_relIndex A _ _ ab bc,i,addition]
  have d := relIndex_mul_relIndex A _ _ ac inf_le_left
  rw [inf_relIndex_left,← relIndex_mul_relIndex A _ _ (ab.trans bc) ht,j] at d
  -- On each side the large index is the same. No cancellation here.
  exact d
end SmithEntropy.Index
