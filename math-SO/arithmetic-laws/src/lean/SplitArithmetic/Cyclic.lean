import SplitArithmetic.Many

/-! No rank restriction in the cyclic-quotient argument. The lift
factors through the stationary columns after subtraction of a scalar. -/
namespace SplitArithmetic.Build
open Matrix
variable {ι G : Type} [Fintype ι] [AddCommGroup G]
  {P M : ArrayZ ι} {q : Col ι →ₗ[ℤ] G} {L : Submodule ℤ G} {T : G →ₗ[ℤ] G}

theorem respects_split (e : Presents P q) (v : Col ι) : q (P *ᵥ v) = q v := by
  rw [eq_comm,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,e.2]
  exact ⟨v,rfl⟩

def OneClass (L : Submodule ℤ G) := ∃ u, ∀ v, ∃ k : ℤ, v - k • u ∈ L
def Preserves (L : Submodule ℤ G) (T : G →ₗ[ℤ] G) := ∀ x ∈ L, T x ∈ L

theorem take_scalar (c : OneClass L) (h : Preserves L T) :
    ∃ d : ℤ, ∀ x, T x - d • x ∈ L := by
  obtain ⟨u,g⟩ := c
  obtain ⟨d,p⟩ := g (T u)
  refine ⟨d,fun x => ?_⟩
  obtain ⟨k,y⟩ := g x
  have e := L.add_mem (L.sub_mem (h _ y) (L.smul_mem d y)) (L.smul_mem k p)
  rw [map_sub,map_zsmul,smul_sub,smul_sub,smul_smul,smul_smul,mul_comm k d] at e
  convert e using 1
  abel

theorem stationary_lift [Module.Free ℤ G] (e : Realizes P q L) (h : ∀ x, T x ∈ L) :
    ∃ F : G →ₗ[ℤ] Col ι, ∀ x, P *ᵥ F x = F x ∧ q (F x) = T x := by
  let A := (relations P).ker
  have t (x : A) : q x.val ∈ L := by
    rw [← e.2]
    exact ⟨_,x.property,rfl⟩
  let f := (q ∘ₗ A.subtype).codRestrict L t
  have u : Function.Surjective f := by
    intro y
    obtain ⟨x,v,z⟩ := Submodule.mem_map.mp (e.2.symm ▸ y.property :
      y.val ∈ Submodule.map q (relations P).ker)
    exact ⟨⟨x,v⟩,Subtype.ext z⟩
  obtain ⟨F,g⟩ := Module.projective_lifting_property f (T.codRestrict L h) u
  refine ⟨A.subtype ∘ₗ F,fun x => ⟨?_,congrArg (fun a => (a x).val) g⟩⟩
  have v : relations P (F x).val = 0 := (F x).property
  rw [relations_at,boundary,sub_eq_zero] at v
  exact v.symm

theorem forced (e : Realizes P q L) (c : M * P = P * M)
    (h : ∀ z, q (M *ᵥ z) = T (q z)) : Preserves L T := by
  intro x u
  rw [← e.2] at u ⊢
  obtain ⟨z,b,rfl⟩ := Submodule.mem_map.mp u
  rw [LinearMap.mem_ker,relations_at,boundary,sub_eq_zero] at b
  refine ⟨M *ᵥ z,?_,h _⟩
  change relations P (M *ᵥ z) = 0
  rw [relations_at,boundary,sub_eq_zero,mulVec_mulVec,← c,← mulVec_mulVec,← b]

variable [DecidableEq ι] [Nonempty ι]

def Performed (P : ArrayZ ι) (q : Col ι →ₗ[ℤ] G) (T : G →ₗ[ℤ] G) :=
  ∃ M : ArrayZ ι, Legal M ∧ M * P = P * M ∧ ∀ z, Bag z → q (M *ᵥ z) = T (q z)

theorem exact_columns (s : Sheet P) (e : Presents P q) :
    Performed P q T ↔ ∃ M : ArrayZ ι, M * P = P * M ∧ ∀ z, q (M *ᵥ z) = T (q z) := by
  constructor
  · rintro ⟨M,_,c,f⟩
    refine ⟨M,c,fun z => ?_⟩
    obtain ⟨x,y,u,v,rfl⟩ := parts z
    rw [mulVec_sub,map_sub,f _ u,f _ v,map_sub,map_sub]
  rintro ⟨M,c,f⟩
  obtain ⟨N,b,v,g⟩ := repair s q.toAddMonoidHom (respects_split e) c
  exact ⟨N,positive_legal b,v,fun z _ => (g z).trans (f z)⟩

theorem cyclic_image [Module.Free ℤ G] (s : Sheet P) (e : Realizes P q L)
    (c : OneClass L) : Performed P q T ↔ Preserves L T := by
  rw [exact_columns s e.1]
  constructor
  · rintro ⟨M,y,f⟩
    exact forced e y f
  intro h
  obtain ⟨d,t⟩ := take_scalar c h
  obtain ⟨F,v⟩ := stationary_lift (T:=T-d • LinearMap.id) e t
  let g := d • LinearMap.id + F ∘ₗ q
  have a (x) : g x = d • x + F (q x) := rfl
  refine ⟨LinearMap.toMatrix' g,?_,?_⟩
  · apply commutes_at_once.mp
    intro z _
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,a,a,respects_split e.1,
      mulVec_add,mulVec_smul,(v _).1]
  intro z
  rw [LinearMap.toMatrix'_mulVec,a,map_add,map_zsmul,(v _).2]
  change d • q z + (T (q z) - d • q z) = _
  abel

/-- The action is an arbitrary function. No additive structure is assumed on it. -/
def OnPiles (P : ArrayZ ι) (q : Col ι →ₗ[ℤ] G) (f : G → G) :=
  ∃ M : ArrayZ ι, Legal M ∧ (∀ x, Bag x → M *ᵥ (P *ᵥ x) = P *ᵥ (M *ᵥ x)) ∧
    ∀ z, Bag z → q (M *ᵥ z) = f (q z)

theorem additive_on_classes (s : Sheet P) (e : Presents P q) {f : G → G}
    (h : OnPiles P q f) : ∀ x y, f (x+y) = f x + f y := by
  have a : Arity 1 P := ⟨split_entry s.two,fun j => by simpa using split_size s.two j,s.reach⟩
  obtain ⟨M,_,_,g⟩ := h
  intro x y
  obtain ⟨u,hu,rfl⟩ := all_bags (by decide) a e x
  obtain ⟨v,hv,rfl⟩ := all_bags (by decide) a e y
  rw [← g u hu, ← g v hv, ← map_add, ← g _ (bag_more hu hv.1), mulVec_add, map_add]
theorem cyclic_functions [Module.Free ℤ G] (s : Sheet P) (e : Realizes P q L)
    (c : OneClass L) (f : G → G) :
    OnPiles P q f ↔ (∀ x y, f (x+y) = f x + f y) ∧ (∀ x ∈ L, f x ∈ L) := by
  constructor
  · intro h
    have b := additive_on_classes s e.1 h
    let T : G →ₗ[ℤ] G := (AddMonoidHom.mk' f b).toIntLinearMap
    obtain ⟨M,v,a,z⟩ := h
    exact ⟨b,(cyclic_image (T:=T) s e c).mp ⟨M,v,commutes_at_once.mp a,z⟩⟩
  rintro ⟨b,t⟩
  let T : G →ₗ[ℤ] G := (AddMonoidHom.mk' f b).toIntLinearMap
  obtain ⟨M,v,a,z⟩ := (cyclic_image (T:=T) s e c).mpr t
  exact ⟨M,v,commutes_at_once.mpr a,z⟩

end SplitArithmetic.Build
