module

public import SmithLayers.Pin
public import SmithLayers.Index

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N] {p : Chain n}
variable (A B C : AddSubgroup M)

abbrev Tag (n : ℕ) := Fin (n+1) ⊕ Fin (n+1) ⊕ Fin n
abbrev Room (n : ℕ) (M : Type) := Tag n → M

def X (i : Fin (n+1)) : M →+ Room n M := AddMonoidHom.single (fun _ => M) (.inl i)
def Y (i : Fin (n+1)) : M →+ Room n M := AddMonoidHom.single (fun _ => M) (.inr (.inl i))
def W (i : Fin n) : M →+ Room n M := AddMonoidHom.single (fun _ => M) (.inr (.inr i))

inductive Edge (p : Chain n) : Room n M → Prop
  | xb (i : Fin (n+1)) (z : M) (h : z ∈ B) : Edge p (X i z)
  | ya (i : Fin (n+1)) (z : M) (h : z ∈ A) : Edge p (Y i z)
  | xy (i : Fin (n+1)) (z : M) (h : z ∈ C) : Edge p (X i z - Y i z)
  | wa (i : Fin n) (z : M) (h : z ∈ A) : Edge p (W i z - X (p.l i) z)
  | wb (i : Fin n) (z : M) (h : z ∈ B) : Edge p (W i z - Y (p.r i) z)
  | wc (i : Fin n) (z : M) (h : z ∈ C) : Edge p (W i z - X i.succ z)

def relations (p : Chain n) : AddSubgroup (Room n M) :=
  AddSubgroup.closure {v | Edge A B C p v}

abbrev Presented (p : Chain n) := Room n M ⧸ relations A B C p
def forget (p : Chain n) := QuotientAddGroup.mk' (relations A B C p)

theorem cancel_edge {u : Room n M} (h : Edge A B C p u) : forget A B C p u = 0 :=
  (QuotientAddGroup.eq_zero_iff u).mpr (AddSubgroup.subset_closure h)

theorem edge_eq {u v : Room n M} (h : Edge A B C p (u-v)) :
    forget A B C p u = forget A B C p v := by
  have := cancel_edge A B C h
  rwa [map_sub,sub_eq_zero] at this

def universal (p : Chain n) : Diagram A B C p (Presented A B C p) where
  x i := (forget A B C p).comp (X i)
  y i := (forget A B C p).comp (Y i)
  w i := (forget A B C p).comp (W i)
  xb i z h := cancel_edge A B C (.xb i z h)
  ya i z h := cancel_edge A B C (.ya i z h)
  xy i z h := edge_eq A B C (.xy i z h)
  wa i z h := edge_eq A B C (.wa i z h)
  wb i z h := edge_eq A B C (.wb i z h)
  wc i z h := edge_eq A B C (.wc i z h)

variable {A B C}

def assemble (d : Diagram A B C p N) : Room n M →+ N :=
  let f : Tag n → M →+ N := Sum.elim d.x (Sum.elim d.y d.w)
  AddMonoidHom.mk' (fun z => ∑ i, f i (z i))
    (fun _ _ => by simp [Finset.sum_add_distrib])

theorem at_tag (d : Diagram A B C p N) (i : Tag n) (z : M) :
    assemble d (Pi.single i z) = Sum.elim d.x (Sum.elim d.y d.w) i z := by
  rcases i with i|i|i <;> simp [assemble,Pi.single_apply,apply_ite]

theorem as_x (d : Diagram A B C p N) (i : Fin (n+1)) (z : M) :
    assemble d (X i z) = d.x i z := at_tag d (.inl i) z

theorem as_y (d : Diagram A B C p N) (i : Fin (n+1)) (z : M) :
    assemble d (Y i z) = d.y i z := at_tag d (.inr (.inl i)) z

theorem as_w (d : Diagram A B C p N) (i : Fin n) (z : M) :
    assemble d (W i z) = d.w i z := at_tag d (.inr (.inr i)) z

theorem respects (d : Diagram A B C p N) : relations A B C p ≤ (assemble d).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro u h
  rw [SetLike.mem_coe,AddMonoidHom.mem_ker]
  change Edge A B C p u at h
  cases h with
  | xb i z h => rw [as_x,d.xb i z h]
  | ya i z h => rw [as_y,d.ya i z h]
  | xy i z h => rw [map_sub,as_x,as_y,d.xy i z h,sub_self]
  | wa i z h => rw [map_sub,as_w,as_x,d.wa i z h,sub_self]
  | wb i z h => rw [map_sub,as_w,as_y,d.wb i z h,sub_self]
  | wc i z h => rw [map_sub,as_w,as_x,d.wc i z h,sub_self]

def descend (d : Diagram A B C p N) : Presented A B C p →+ N :=
  QuotientAddGroup.lift _ (assemble d) (respects d)

theorem factor (A B C : AddSubgroup M) (p : Chain n) :
    (descend (witness A B C p)).comp ((universal A B C p).x 0) = firstMap A B C := by
  ext z
  exact (as_x (witness A B C p) 0 z).trans (DFunLike.congr_fun (witness_factor p A B C) z)

end SmithLayers.Pins
