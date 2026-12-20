module

public import AbsoluteShtuka.Recognition.Queries

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition.Sync
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem AbsoluteShtuka.Realization
set_option maxHeartbeats 2800000
variable {A B : ArithmeticGaussianGeometry} (D : Sync A B) (p : Nat.Primes) {i j : Type} [Fintype i] [Fintype j]
def pull (X : Sublattice ((T A p).Sub i)) (Y : Sublattice ((T B p).Sub i)) :
    Sublattice ((T A p).Sub i) where
  carrier := {x | x ∈ X ∧ ∃ y ∈ Y, (D.l p).link x y}
  infClosed' := by
    rintro x ⟨a,u,c,e⟩ y ⟨b,v,d,f⟩
    exact ⟨X.inf_mem a b,_,Y.inf_mem c d,(D.l p).meet e f⟩
  supClosed' := by
    rintro x ⟨a,u,c,e⟩ y ⟨b,v,d,f⟩
    exact ⟨X.sup_mem a b,_,Y.sup_mem c d,(D.l p).join e f⟩

abbrev lat (i : Type) [Fintype i] := D.pull p ((T A p).L i) ((T B p).L i)
abbrev cl (i : Type) [Fintype i] := D.pull p ((T A p).C i) ((T B p).C i)

def internal (ha : Verified A) (h : D.Matches) : LocalCore.Allowed A p where
  lat := D.lat p
  cl := D.cl p
  small _ _ _ a := a.1
  inside _ _ _ a := a.1
  sub := by
    rintro i _ _ ⟨x,_,y,m⟩
    exact ⟨(T A p).L_le_C _ x,_,(T B p).L_le_C _ y,m⟩
  basic i _ := ⟨(T A p).pow_mem i,_,(T B p).pow_mem i,D.base p i⟩
  inv := by
    rintro i j _ _ t _ ⟨x,_,y,m⟩ _ ⟨u,_,v,n⟩
    exact ⟨(T A p).inf_comap_mem t _ x _ u,_,(T B p).inf_comap_mem t _ y _ v,(D.l p).meet m ((D.l p).pre t n)⟩
  add := by
    rintro i j _ _ t _ ⟨x,_,y,m⟩ _ ⟨u,_,v,n⟩
    exact ⟨(T A p).map_sup_mem t _ x _ u,_,(T B p).map_sup_mem t _ y _ v,(D.l p).join ((D.l p).map t m) n⟩
  split := by
    intro i j _ _ _ t s e
    constructor
    · rintro _ ⟨x,_,y,m⟩
      exact ⟨((T A p).map_mem' t s e).1 _ x,_,((T B p).map_mem' t s e).1 _ y,(D.l p).map t m⟩
    · rintro _ ⟨x,_,y,m⟩
      exact ⟨((T A p).map_mem' t s e).2 _ x,_,((T B p).map_mem' t s e).2 _ y,(D.l p).pre s m⟩
  sum := by
    rintro i j _ _ _ ⟨x,_,y,m⟩ _ ⟨u,_,v,n⟩
    exact ⟨(T A p).directSum_mem _ x _ u,_,(T B p).directSum_mem _ y _ v,(D.l p).sum m n⟩
  closed := by
    intro i _ x a hx e
    choose y hy m using fun n => (hx n).2
    obtain ⟨b,k,r⟩ := (D.l p).lift (h.2.1 p) m e
    exact ⟨(T A p).closed x a (fun n => (hx n).1) e,b,(T B p).closed y b hy k,r⟩
  shift := by
    rintro t i _ _ ⟨x,_,y,m⟩
    exact ⟨(LocalCore.full _).shift t _ x,_,(LocalCore.full _).shift t _ y,
      D.scale p t ((T A p).L_le_C _ x) ((T B p).L_le_C _ y) m⟩
  zero i _ := ⟨(T A p).bot_mem' i,_,(T B p).bot_mem' i,(D.l p).zero i⟩
  map := by
    rintro i j _ _ t _ ⟨x,_,y,m⟩
    exact ⟨(T A p).map_mem_C t _ x,_,(T B p).map_mem_C t _ y,(D.l p).map t m⟩
  pull := by
    rintro i j _ _ t _ ⟨x,_,y,m⟩ _ ⟨u,_,v,n⟩
    exact ⟨(T A p).inf_comap_mem_C t _ x _ u,_,(T B p).inf_comap_mem_C t _ y _ v,(D.l p).meet m ((D.l p).pre t n)⟩
  diag := by
    rintro i j _ _ _ ⟨x,_,y,m⟩ _ ⟨u,_,v,n⟩
    exact ⟨(T A p).directSum_mem_C _ x _ u,_,(T B p).directSum_mem_C _ y _ v,(D.l p).sum m n⟩
  scale := by
    rintro t i _ _ ⟨x,_,y,m⟩
    exact ⟨(T A p).scale_mem_C t _ x,_,(T B p).scale_mem_C t _ y,D.scale p t x y m⟩
  thicken := by
    rintro t i _ _ ⟨x,_,y,m⟩
    exact ⟨(T A p).sup_scale_mem_L t _ x,_,(T B p).sup_scale_mem_L t _ y,D.tube p t m⟩
  limit := by
    intro i _ x hx e
    choose y hy m using fun n => (hx n).2
    have d : ∀ n : ℕ, y n = (T B p).subInProof n (y (n+1)) := by
      intro n
      apply (D.l p).single (h.2.1 p) (m n)
      rw [e n]
      exact D.tube p _ (m _)
    obtain ⟨a,xa,ea⟩ := (T A p).limit x (fun n => (hx n).1) e
    obtain ⟨b,yb,eb⟩ := (T B p).limit y hy d
    exact ⟨a,⟨xa,b,yb,D.glue p xa yb fun n => by rw [subInProof,subInProof,ea,eb];exact m n⟩,ea⟩
  points := by
    intro i _ x
    obtain ⟨y,m⟩ := (show x ∈ D.r.dom i by rw [D.rational ha h]; trivial)
    exact ⟨(A.isPure_and_localRank_eq_rank p x).1.1,_,(B.isPure_and_localRank_eq_rank p y).1.1,D.sp p m⟩
  action := by
    rintro g i _ _ ⟨x,_,y,m⟩
    exact ⟨(A.localAct p).mem g _ x,_,(B.localAct p).mem g _ y,D.action p g x y m⟩

theorem covers (ha : Verified A) (h : D.Matches) (i : Type) [Fintype i] :
    D.lat p i = (T A p).L i ∧ D.cl p i = (T A p).C i :=
  (ha.minimal.2 p).1.1 (D.internal p ha h) i

theorem entire (ha : Verified A) (h : D.Matches) (i : Type) [Fintype i] :
    (D.l p).dom i = Set.univ := by
  refine (ha.minimal.2 p).1.2 ⟨(D.l p).dom,(D.l p).linear,?_,(D.l p).closed (h.2.1 p)⟩ i
  intro j _ x a
  have k : x ∈ D.cl p j := (D.covers p ha h j).2.symm ▸ a
  exact ⟨_,k.2.choose_spec.2⟩

#print axioms internal
#print axioms covers
#print axioms entire
end AbsoluteShtuka.Recognition.Sync
