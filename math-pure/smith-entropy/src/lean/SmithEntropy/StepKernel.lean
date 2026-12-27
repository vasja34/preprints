module

public import SmithEntropy.Probe

@[expose] public section
noncomputable section

/-! Subtract the latent vector seen on the two unfilled coordinates. Its difference in the finite quotient measures exactly the first step. -/

namespace SmithEntropy.Probe

open AddSubgroup SmithEntropy.Flag Layers Gluing
variable {I J G : Type} [AddCommGroup G]
variable (g : Gluing I J G) (m : ℕ)

def latent : ArraySpace I J (Fin 3) →+ Ambient I J where
  toFun a := (fun s => a.1 s 1,fun t => a.2 t 0)
  map_zero' := rfl
  map_add' _ _ := rfl

def measure := g.difference.comp latent

theorem law (a : ArraySpace I J (Fin 3)) :
    a ∈ ambientFlag left right (columns m) I J 1 ↔ readRow a 2 = m • latent a := by
  rw [mem_ambient, Prod.ext_iff,funext_iff,funext_iff]
  apply and_congr
  · apply forall_congr'
    intro s
    rw [first m left (j:=0) (l:=1) (by decide) (by decide) (by decide) (fun _ => Iff.rfl)]
    simp [readRow,latent]
  · apply forall_congr'
    intro t
    rw [first m right (j:=1) (l:=0) (by decide) (by decide) (by decide) (fun _ => Iff.rfl)]
    simp [readRow,latent]

theorem old (a : ArraySpace I J (Fin 3)) :
    a ∈ ambientFlag left right (columns m) I J 0 ↔
      latent a = 0 ∧ readRow a 2 = 0 := by
  rw [mem_ambient]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨Prod.ext (funext fun s => (initial ..).mp (l s) 1 (by simp [left]))
      (funext fun t => (initial ..).mp (r t) 0 (by simp [right])),
      Prod.ext (funext fun s => (initial ..).mp (l s) 2 (by simp [left]))
      (funext fun t => (initial ..).mp (r t) 2 (by simp [right]))⟩
  · rintro ⟨l,h⟩
    have a1 := congrArg Prod.fst l
    have a2 := congrArg Prod.snd l
    have b1 := congrArg Prod.fst h
    have b2 := congrArg Prod.snd h
    constructor
    · intro s; rw [initial]; intro j e
      fin_cases j
      · exact (e rfl).elim
      · exact congrFun a1 s
      · exact congrFun b1 s
    · intro t; rw [initial]; intro j e
      fin_cases j
      · exact congrFun a2 t
      · exact (e rfl).elim
      · exact congrFun b2 t

theorem read_column (x : Ambient I J) :
    latent (column (columns m) I J 0 x) = x ∧
    readRow (column (columns m) I J 0 x) 2 = m • x := by
  constructor <;> ext <;> simp [latent,readRow,column,axisMap,vector,columns,mul_comm]

def initial_plus :=
  g.restricted left right (columns m) 0 ⊔ g.lattice.map (column (columns m) I J 0)

theorem kernel :
    initial_plus g m = g.restricted left right (columns m) 1 ⊓ (measure g).ker := by
  apply le_antisymm
  · apply le_inf
    · have h := into_next left right (columns m) I J 0
      apply le_inf
      · exact le_trans (sup_le_sup (inf_le_left : g.restricted left right (columns m) 0 ≤
          ambientFlag left right (columns m) I J 0)
          (show g.lattice.map (column (columns m) I J 0) ≤ (column (columns m) I J 0).range from
            by rw [AddMonoidHom.range_eq_map];exact map_mono le_top)) h
      · exact sup_le inf_le_right (in_lattice _ g _)
    · apply sup_le
      · intro a h
        change g.difference (latent a) = 0
        rw [((old m a).mp h.1).1,map_zero]
      · rintro _ ⟨x,hx,rfl⟩
        change g.difference (latent _) = 0
        rw [(read_column m x).1]
        exact hx
  · rintro a ⟨⟨ha,hb⟩,k⟩
    have lx : latent a ∈ g.lattice := k
    let y := column (columns m) I J 0 (latent a)
    have y0 : y ∈ g.lattice.map (column (columns m) I J 0) := ⟨_,lx,rfl⟩
    refine mem_sup.mpr ⟨a-y,⟨(old m _).mpr ?_, (g.integral _).sub_mem hb (in_lattice _ g _ y0)⟩, y,y0,
      sub_add_cancel _ _⟩
    obtain ⟨ly,ry⟩ := read_column m (latent a)
    rw [map_sub,show latent y = _ from ly,sub_self]
    have e : readRow (a-y) 2 = readRow a 2 - readRow y 2 := rfl
    rw [e,(law m a).mp ha,show readRow y 2 = _ from ry,sub_self]
    exact ⟨rfl,rfl⟩

end SmithEntropy.Probe
