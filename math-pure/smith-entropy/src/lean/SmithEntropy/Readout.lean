module

public import SmithEntropy.StepKernel

@[expose] public section
noncomputable section

/-! The first jump sees precisely a multiplication kernel. Its group is intrinsic even though the representative lift uses both surjections. -/

namespace SmithEntropy.Probe

open AddSubgroup SmithEntropy.Flag Layers Gluing
variable {I J G : Type} [AddCommGroup G]
variable (g : Gluing I J G) (m : ℕ)

theorem image :
    (g.restricted left right (columns m) 1).map (measure g) = killed G m := by
  apply le_antisymm
  · rintro _ ⟨a,⟨h,k⟩,rfl⟩
    have last := (g.integral_iff _).mp k 2
    rw [(law m _).mp h] at last
    change g.difference (m • latent a) = 0 at last
    rw [map_nsmul] at last
    exact last
  · intro t ht
    obtain ⟨x,hx⟩ := g.ontoL t
    obtain ⟨y,hy⟩ := g.ontoR t
    let a : ArraySpace I J (Fin 3) :=
      (fun i => ![0,x i,m • x i], fun j => ![0,y j,0])
    have lat : latent a = (x,0) := rfl
    have endrow : readRow a 2 = m • latent a := by rw [lat]; ext <;> simp [a,readRow]
    refine ⟨a,⟨(law m a).mpr endrow,(g.integral_iff _).mpr ?_⟩,?_⟩
    · intro j
      fin_cases j
      · exact g.lattice.zero_mem
      · exact g.aligned.mpr (hx.trans hy.symm)
      · change readRow a 2 ∈ g.lattice
        rw [endrow,lat,g.aligned]
        change g.left (m • x) = g.right (m • (0 : J → ℤ))
        rw [smul_zero,map_zero,map_nsmul,hx]
        exact ht
    · change g.difference (latent a) = _
      rw [lat];simp [difference,hx]

theorem first_index :
    g.jump left right (columns m) 0 = Nat.card (killed G m) := by
  change (initial_plus g m).relIndex (g.restricted left right (columns m) 1) = _
  rw [kernel,inf_relIndex_left,relIndex_ker,image]

def reading (p : Prime) (k : ℕ) :=
  (g.jump left right (columns (p.val^k)) 0).factorization p.val

theorem observable (p : Prime) (k : ℕ) :
    reading g p (k+1) - reading g p k = layer G (p,k) := by
  simp [reading,first_index,layer,lengthAt]

end SmithEntropy.Probe
