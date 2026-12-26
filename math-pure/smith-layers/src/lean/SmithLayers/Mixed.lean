module

public import SmithLayers.Pin

@[expose] public section
namespace SmithLayers
namespace Mixed
variable {O : Type*} [AddCommGroup O] (c : O →+ O) (P Q : AddSubgroup O)

/-- O is the integral box itself. c acts by the scalar p^e.
The inverse-image law is imposed only on P. -/
def high : AddSubgroup (O × O) where
  carrier := {z | z.2 ∈ Q ∧ c z.1 - z.2 ∈ P}
  zero_mem' := ⟨Q.zero_mem,by simp⟩
  add_mem' := by
    rintro ⟨x,y⟩ ⟨a,b⟩ ⟨u,v⟩ ⟨g,h⟩
    refine ⟨Q.add_mem u g,?_⟩
    change c (x+a) - (y+b) ∈ P
    rw [map_add,add_sub_add_comm]
    exact P.add_mem v h
  neg_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    refine ⟨Q.neg_mem u,?_⟩
    change c (-x) - -y ∈ P
    rw [map_neg,show -c x - -y = -(c x - y) by abel]
    exact P.neg_mem v

def mix : (O × O) →+ (O × O) where
  toFun z := (z.1+z.2,c z.2)
  map_zero' := by simp
  map_add' := by
    rintro ⟨x,y⟩ ⟨a,b⟩
    apply Prod.ext <;> simp
    abel

def low := (P.prod Q).map (mix c)
def second : (O × O) →+ O := AddMonoidHom.snd O O

theorem project :
    (high c P Q).map second = Q ⊓ (P ⊔ c.range) := by
  ext b
  constructor
  · rintro ⟨⟨a,y⟩,⟨h,g⟩,rfl⟩
    change y ∈ Q ⊓ (P ⊔ c.range)
    refine ⟨h,AddSubgroup.mem_sup.mpr ⟨-(c a-y),P.neg_mem g,c a,⟨a,rfl⟩,?_⟩⟩
    abel
  · rintro ⟨h,g⟩
    obtain ⟨u,v,_,⟨a,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp g
    refine ⟨(a,u+c a),⟨h,?_⟩,rfl⟩
    change c a - (u+c a) ∈ P
    rw [show c a - (u+c a) = -u by abel]
    exact P.neg_mem v

theorem preimage (stableP : P.map c ≤ P) (stable : Q.map c ≤ Q) (sat : ∀ a, c a ∈ P → a ∈ P) :
    high c P Q ⊓ (Q.map c).comap second = low c P Q := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨⟨_,v⟩,h⟩
    change b ∈ Q.map c at h
    obtain ⟨y,u,rfl⟩ := h
    refine ⟨(a-y,y),⟨sat (a-y) ?_,u⟩,?_⟩
    · rw [map_sub]
      exact v
    · change (a-y+y,c y) = (a,c y)
      rw [sub_add_cancel]
  · rintro ⟨⟨x,y⟩,⟨s,t⟩,w⟩
    change (x+y,c y) = (a,b) at w
    cases w
    refine ⟨⟨?_,?_⟩,⟨y,t,rfl⟩⟩
    · exact stable ⟨y,t,rfl⟩
    · change c (x+y) - c y ∈ P
      rw [map_add,add_sub_cancel_right]
      exact stableP ⟨x,s,rfl⟩

theorem inside (stable : Q.map c ≤ Q) : Q.map c ≤ Q ⊓ (P ⊔ c.range) := by
  refine le_inf stable (le_trans ?_ le_sup_right)
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

/-- The only interval identifications needed here are a marked projection
and intersection on its target. The right side is evaluated by the scalar law. -/
theorem accounting {M : Type*} [AddCommMonoid M]
    (stableP : P.map c ≤ P) (stableQ : Q.map c ≤ Q) (sat : ∀ a, c a ∈ P → a ∈ P)
    (d : AddSubgroup O → AddSubgroup O → M)
    (D : AddSubgroup (O × O) → AddSubgroup (O × O) → M)
    (adm : AddSubgroup O → Prop)
    (a : adm (Q.map c)) (b : adm (P ⊔ c.range)) (j : adm (Q ⊓ (P ⊔ c.range)))
    (proj : ∀ V, adm V → D (high c P Q) (high c P Q ⊓ V.comap second) =
      d ((high c P Q).map second) V)
    (meet : ∀ V, adm V → d Q V = d Q (Q ⊓ V))
    (chain : ∀ V, adm V → Q.map c ≤ V → V ≤ Q → d Q (Q.map c) = d Q V + d V (Q.map c)) :
    D (high c P Q) (low c P Q) + d Q (P ⊔ c.range) = d Q (Q.map c) := by
  rw [← preimage c P Q stableP stableQ sat,proj _ a,project,meet _ b,add_comm]
  exact (chain _ j (inside c P Q stableQ) inf_le_left).symm

end Mixed
end SmithLayers
