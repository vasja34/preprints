import SplitArithmetic.Terminal

/-! The two tests prescribe a marked abelian group on one finite
connected sheet. Requiring pairwise distinct siblings costs no
additional hypothesis on the target. -/
namespace SplitArithmetic.Build
open Module
variable {G : Type} [AddCommGroup G] {h : ℕ} {L : Submodule ℤ G}

def possible (distinct : Bool) (h : ℕ) (L : Submodule ℤ G) :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (P : ArrayZ ι) (q : Col ι →ₗ[ℤ] G),
    Arity h P ∧ Realizes P q L ∧ (distinct = true → Distinct P)

theorem build [Module.Finite ℤ G] (p : 0 < h) (g : Generates L) (l : Length h L) :
    possible true h L := by
  obtain ⟨w,rfl⟩ := g
  obtain ⟨χ,b,d⟩ := l
  obtain ⟨n,q,v,z⟩ := labels b (RankSlots G)
  have c : Fintype.card (RankSlots G ⊕ Reserve n h) =
      finrank ℤ G + Fintype.card (Reserve n h) := by rw [Fintype.card_sum,Fintype.card_fin]
  have a : h < Fintype.card (RankSlots G ⊕ Reserve n h) := by
    rw [c,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨V,k⟩ := relations_list v c
  obtain ⟨W,f,s⟩ := positions v k z d
  obtain ⟨P,U,t⟩ := design p a W V s
  have e : Nonempty (RankSlots G ⊕ Reserve n h) := ⟨.inr none⟩
  obtain ⟨y,m,u⟩ := identify v k t
  refine ⟨P.Names,inferInstance,⟨P.back none⟩,P.matrix,y,P.legal.1,?_,fun _ => P.legal.2⟩
  exact P.realizes_mark m (Fintype.card_fin _).symm (fun i => (u i).trans (f i))

theorem prescribed_pair [Module.Finite ℤ G] (p : 0 < h) (distinct : Bool) :
    possible distinct h L ↔ Generates L ∧ Length h L := by
  constructor
  · rintro ⟨ι,f,u,P,q,a,e,_⟩
    exact required p a e
  rintro ⟨g,l⟩
  obtain ⟨ι,f,u,P,q,a,e,k⟩ := build p g l
  exact ⟨ι,f,u,P,q,a,e,fun _ => k rfl⟩

theorem binary [Module.Finite ℤ G] (d : Bool) :
    possible d 1 L ↔ Generates L := by
  rw [prescribed_pair (by decide),and_iff_left_iff_imp]
  intro _
  exact ⟨0,fun _ => ⟨0,Subsingleton.elim ..⟩,fun _ _ => Subsingleton.elim ..⟩

theorem ternary (d : Bool) : ¬possible d 2 (⊤ : Submodule ℤ G) := by
  rintro ⟨ι,f,u,P,q,a,e,_⟩
  obtain ⟨χ,v,l⟩ := (required (by decide) a e).2
  obtain ⟨x,b⟩ := v 1
  exact one_ne_zero (b.symm.trans (show χ x = 0 from l (Submodule.mem_top ..)))

theorem arity_control :
    possible true 1 (⊤ : Submodule ℤ ℤ) ∧ ¬ possible false 2 (⊤ : Submodule ℤ ℤ) := by
  refine ⟨(binary _).mpr ?_,ternary _⟩
  unfold Generates RankSlots
  rw [finrank_self]
  exact ⟨LinearMap.proj (0:Fin 1), LinearMap.range_eq_top.mpr (fun y => ⟨fun _ => y,rfl⟩)⟩

end SplitArithmetic.Build
