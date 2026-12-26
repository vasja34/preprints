module

public import SmithLayers.Relations

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N] {p : Chain n}
variable (A B C : AddSubgroup M)

abbrev Defect := domain A B C ⧸ old A B C

def multiples (M : Type) [AddCommGroup M] (m : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom (α:=M) m).range
abbrev Mod (M : Type) [AddCommGroup M] (m : ℕ) := M ⧸ multiples M m
def modMap (M : Type) [AddCommGroup M] (m : ℕ) := QuotientAddGroup.mk' (multiples M m)

theorem mod_zero (x : M) (m : ℕ) : modMap M m x = 0 ↔ ∃ y, m • y = x :=
  QuotientAddGroup.eq_zero_iff x

def transportMod (e : M ≃+ N) (m : ℕ) : Mod M m ≃+ Mod N m :=
  iso_quot _ ((modMap N m).comp e.toAddMonoidHom)
    ((QuotientAddGroup.mk'_surjective _).comp e.surjective) (by
      intro x
      rw [AddMonoidHom.comp_apply,mod_zero]
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨e y,(map_nsmul e m y).symm⟩
      rintro ⟨y,h⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,e.injective ((map_nsmul e m z).trans h)⟩)

variable (p : Chain n)

def pinned (i : Fin (n+1)) : AddSubgroup (Room n M) :=
  relations A B C p ⊔ (domain A B C).map (X i)

abbrev initial := pinned A B C p 0
abbrev last := pinned A B C p (Fin.last n)
abbrev outcome := (pin (universal A B C p) 0).range

theorem pinned_iff (i : Fin (n+1)) (x : Room n M) :
    x ∈ pinned A B C p i ↔ forget A B C p x ∈ (pin (universal A B C p) i).range := by
  constructor
  · intro h
    obtain ⟨r,u,_,⟨z,v,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp h
    refine ⟨⟨z,v⟩,?_⟩
    rw [map_add,show forget A B C p r = 0 from (QuotientAddGroup.eq_zero_iff _).mpr u,zero_add]
    rfl
  rintro ⟨z,v⟩
  have h : forget A B C p (x - X i z.val) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact v.symm
  exact AddSubgroup.mem_sup.mpr ⟨_,(QuotientAddGroup.eq_zero_iff _).mp h,_,
    ⟨z.val,z.property,rfl⟩,sub_add_cancel _ _⟩

theorem multiple_iff (i : Fin (n+1)) (x : Room n M) :
    x ∈ pinned A B C p i ↔ ∃ z : outcome A B C p, p.a i • z.val = forget A B C p x := by
  rw [pinned_iff,pin_multiple]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨⟨_,⟨z,rfl⟩⟩,h⟩
  rintro ⟨⟨_,z,rfl⟩,h⟩
  exact ⟨z,h⟩

theorem pin_le (i : Fin (n+1)) : pinned A B C p i ≤ initial A B C p := by
  intro x h
  obtain ⟨z,a⟩ := (multiple_iff A B C p i _).mp h
  rw [initial,pinned_iff,← a]
  exact (outcome A B C p).nsmul_mem z.property _

def read : initial A B C p →+ outcome A B C p :=
  ((forget A B C p).comp (initial A B C p).subtype).codRestrict _
    (fun x => (pinned_iff A B C p 0 _).mp x.property)

theorem read_onto : Function.Surjective (read A B C p) := by
  intro y
  obtain ⟨x,e⟩ := QuotientAddGroup.mk'_surjective (relations A B C p) y.val
  refine ⟨⟨x,(pinned_iff A B C p 0 _).mpr ?_⟩,Subtype.ext e⟩
  exact (show forget A B C p x = y.val from e).symm ▸ y.property

abbrev Ratio (i : Fin (n+1)) :=
  ↥(initial A B C p) ⧸ (pinned A B C p i).addSubgroupOf (initial A B C p)

def two_pins (i : Fin (n+1)) : Ratio A B C p i ≃+ Mod (Defect A B C) (p.a i) := by
  let e := defectEquiv (universal A B C p) _ (factor A B C p)
  let f := (modMap (outcome A B C p) (p.a i)).comp (read A B C p)
  have h : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective _).comp (read_onto A B C p)
  refine (iso_quot _ f h ?_).trans (transportMod e.symm _)
  intro x
  rw [AddSubgroup.mem_addSubgroupOf,multiple_iff]
  unfold f
  rw [AddMonoidHom.comp_apply,mod_zero]
  exact exists_congr fun z => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

def index := (last A B C p).relIndex (initial A B C p)

theorem index_eq : index A B C p = Nat.card (Mod (Defect A B C) (p.a (Fin.last n))) :=
  Nat.card_congr (two_pins A B C p (Fin.last n)).toEquiv

theorem chain_pos (i : Fin (n+1)) : 0 < p.a i := by
  induction i using (measure (fun k : Fin (n+1) => k.val)).wf.induction with
  | h i ih =>
    cases i using Fin.cases with
    | zero => simp [p.first]
    | succ j =>
      rw [p.add]
      exact Nat.add_pos_left (ih _ (p.left j)) _

theorem pinned_saturation (i : Fin (n+1)) :
    saturation (pinned A B C p i) = saturation (initial A B C p) := by
  ext x
  rw [sat_iff,sat_iff]
  constructor
  · rintro ⟨k,u,m⟩
    exact ⟨k,u,pin_le A B C p i m⟩
  rintro ⟨k,u,m⟩
  refine ⟨(p.a i : ℤ)*k,mul_ne_zero (Int.natCast_ne_zero.mpr (chain_pos p i).ne') u,?_⟩
  rw [mul_smul,natCast_zsmul,multiple_iff,map_nsmul]
  exact ⟨read A B C p ⟨_,m⟩,rfl⟩

theorem saturated_read (i : Fin (n+1)) :
    (saturation (pinned A B C p i)).relIndex (saturation (initial A B C p)) = 1 := by
  rw [pinned_saturation]
  simp

end SmithLayers.Pins
