module

public import AbsoluteShtuka.Realization.LocalShift

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Realization.Domain
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Filter Topology
set_option maxHeartbeats 2000000
variable (T : ClosedSubmoduleSystem) {i : Type} [Fintype i]

theorem up_sup (X Y : (core T).Sub i) : up T (X ⊔ Y) = up T X ⊔ up T Y := rfl

theorem approx (s : ℝ) (X : (core T).Sub i) :
    up T (X ⊔ scale T s ((base T).pow i)) = up T X ⊔ T.scale s (T.o.pow i) := by
  rw [up_sup,basis]

def model : ClosedSubmoduleSystem where
  toLatticeSystem := scaled T
  C := cls T
  L_le_C := fun i _ _ h => T.L_le_C i h
  bot_mem' := T.bot_mem'
  map_mem_C t X h := T.map_mem_C t (up T X) h
  inf_comap_mem_C t X h Y k := T.inf_comap_mem_C t (up T X) h (up T Y) k
  directSum_mem_C X h Y k := T.directSum_mem_C (up T X) h (up T Y) k
  scale s _ _ := scale T s
  scale_mem_C := by
    intro s j _ X h
    change up T (scale T s X) ∈ T.C j
    rw [scale_up T s X h]
    exact T.scale_mem_C s _ h
  scale_eq_shift_neg := by
    intro s j _ X
    apply inject T
    rw [scale_up T s X.1 (T.L_le_C j X.2)]
    exact T.scale_eq_shift_neg s (liftL T X)
  scale_le := by
    intro s hs j _ X h
    change up T (scale T s X) ≤ up T X
    rw [scale_up T s X h]
    exact T.scale_le s hs _ h
  scale_sup_scale := by
    intro s t j _ X h
    have hc : X ⊔ scale T (t-s) ((base T).pow j) ∈ cls T j := by
      change up T _ ∈ T.C j
      erw [approx T]
      exact T.L_le_C j (T.sup_scale_mem_L _ _ h)
    apply inject T
    erw [approx,scale_up T s X h,scale_up T s _ hc,approx]
    exact T.scale_sup_scale _ _ _ h
  sup_scale_mem_L := by
    intro s j _ X h
    change up T (X ⊔ scale T s ((base T).pow j)) ∈ T.L j
    erw [approx T]
    exact T.sup_scale_mem_L s _ h
  rel_eq_iSup_rel_sup_scale := by
    intro j _ X h Y k
    refine (T.rel_eq_iSup_rel_sup_scale _ h _ k).trans (iSup_congr ?_)
    intro n
    exact congrArg₂ T.rel ((approx T n (X ⊔ Y)).symm) ((approx T n Y).symm)
  limit := by
    intro j _ S h e
    obtain ⟨X,m,u⟩ := T.limit (fun n => up T (S n)) h
      (fun n => (congrArg (up T) (e n)).trans (approx T n (S (n+1))))
    let Y := pack T X ((least T).contains j m)
    exact ⟨Y,m,fun n => inject T ((approx T n Y).trans (u n))⟩
  tails := by
    intro j _ X h
    have e := T.tails (up T X) h
    simp_rw [← basis T _ j] at e
    exact e

#print axioms model
end AbsoluteShtuka.Realization.Domain
