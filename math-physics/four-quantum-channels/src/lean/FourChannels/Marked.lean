module

public import AbsoluteShtuka.Results.Construction
public import FourChannels.Scan

@[expose] public section
noncomputable section

/-! The fixed mixed-alphabet sample space of the numerical absolute shtuka.
The mark is an ordered list of distinct coordinates with chosen value names.
Renamings supported on this block are exactly the word permutations. -/

namespace FourChannels.Marked
open ArithmeticProofFramework Equiv

abbrev Index := MixedAlphabetIndex
abbrev Sample := SampleSpace Index
abbrev Words (r k : ℕ) := Word (Fin (r+2)) k

def slot (r : ℕ) {k : ℕ} (l : Fin k) : Index := (r,l.val)
def block (r k : ℕ) := Finset.univ.image (@slot r k)

def read (r k : ℕ) (ω : Sample) : Words r k := fun l => ω (slot r l)

variable {r k : ℕ}

theorem distinct (r k : ℕ) : Function.Injective (@slot r k) := by
  intro i j e
  exact Fin.ext (congrArg Prod.snd e)

theorem block_size (r k : ℕ) : (block r k).card = k := by
  rw [block,Finset.card_image_of_injective _ (distinct r k)]
  simp

theorem in_block (n : Index) : n ∈ block r k ↔ n.1 = r ∧ n.2 < k := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨rfl,i.isLt⟩
  · intro h
    exact Finset.mem_image.mpr ⟨⟨n.2,h.2⟩,Finset.mem_univ _,Prod.ext h.1.symm rfl⟩

theorem slot_mem (r : ℕ) (l : Fin k) : slot r l ∈ block r k :=
  Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩

/-- Overwrite precisely the chosen coordinates, leaving the rest of a sample intact. -/
def write (ω : Sample) (w : Words r k) : Sample :=
  fun n => if h : n.1 = r ∧ n.2 < k then
    Fin.cast (congrArg (· + 2) h.1.symm) (w ⟨n.2,h.2⟩) else ω n

@[simp] theorem read_write (ω : Sample) (w : Words r k) : read r k (write ω w) = w := by
  funext l
  simp [read,write,slot]

theorem outside (ω : Sample) (w : Words r k) {n : Index} (hn : n ∉ block r k) :
    write ω w n = ω n := by
  unfold write
  exact dite_eq_right (mt (in_block _).mpr hn)

theorem equal_sample {ω τ : Sample} (h : read r k ω = read r k τ)
    (f : ∀ n, n ∉ block r k → ω n = τ n) : ω = τ := by
  funext n
  by_cases hn : n ∈ block r k
  · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hn
    exact congrFun h l
  · exact f n hn

@[simp] theorem write_read (ω : Sample) : write ω (read r k ω) = ω :=
  equal_sample (read_write ..) fun _ hn => outside _ _ hn

@[simp] theorem overwrite (ω : Sample) (w u : Words r k) : write (write ω w) u = write ω u := by
  apply equal_sample (r := r) (k := k)
  · simp
  · intro n hn; rw [outside _ _ hn,outside _ _ hn,outside _ _ hn]

def point (w : Words r k) : Sample := write (fun _ => 0) w

@[simp] theorem inhabit (w : Words r k) : read r k (point w) = w := read_write _ _

theorem read_onto (r k : ℕ) : Function.Surjective (read r k) := fun w => ⟨point w,inhabit w⟩

theorem agree {ω τ : Sample} :
    coordinatePartition (block r k) ω τ ↔ read r k ω = read r k τ := by
  rw [coordinatePartition,Setoid.ker_def]
  constructor
  · intro e; funext l
    exact congrFun e ⟨slot r l,slot_mem r l⟩
  · intro e; funext n
    obtain ⟨i,hi⟩ := n
    obtain ⟨l,h,f⟩ := Finset.mem_image.mp hi
    subst i
    exact congrFun e l

def lift (p : Perm (Words r k)) : Perm Sample :=
  ⟨fun ω => write ω (p (read r k ω)),fun ω => write ω (p.symm (read r k ω)),
   fun _ => by simp,fun _ => by simp⟩

@[simp] theorem read_lift (p : Perm (Words r k)) (ω : Sample) :
    read r k (lift p ω) = p (read r k ω) := read_write _ _

theorem renames (p : Perm (Words r k)) : Renaming (lift p) (block r k) := by
  constructor
  · intro ω
    rw [outsidePartition,Setoid.ker_def]
    funext n
    exact outside _ _ n.property
  · intro ω τ h
    rw [agree,read_lift,read_lift,agree.mp h]

def localGroup (r k : ℕ) := subgroupEquivRenamingGroup (block r k)

def supported (p : Perm (Words r k)) : localGroup r k := ⟨lift p,renames p⟩

def global (p : Perm (Words r k)) : renamingGroup Index :=
  ⟨lift p,⟨block r k,renames p⟩⟩

theorem descend {g : Perm Sample} (h : Renaming g (block r k)) (ω : Sample) :
    read r k (g (point (read r k ω))) = read r k (g ω) :=
  agree.mp (h.2 _ _ (agree.mpr (inhabit _)))

def induced (g : localGroup r k) : Perm (Words r k) where
  toFun w := read r k (g.val (point w))
  invFun w := read r k (g.val.symm (point w))
  left_inv w := by
    have hg : Renaming g.val (block r k) := g.property
    have hi : Renaming g.val.symm (block r k) := hg.fderiv_identity
    dsimp only
    rw [descend hi,Equiv.symm_apply_apply,inhabit]
  right_inv w := by
    have hg : Renaming g.val (block r k) := g.property
    dsimp only
    rw [descend hg,Equiv.apply_symm_apply,inhabit]

theorem induce_read (g : localGroup r k) (ω : Sample) :
    induced g (read r k ω) = read r k (g.val ω) := descend g.property ω

theorem lift_unique (g : Perm Sample) (h : Renaming g (block r k))
    (p : Perm (Words r k)) (hp : ∀ ω, read r k (g ω) = p (read r k ω)) : g = lift p := by
  apply Equiv.ext
  intro ω
  apply equal_sample (r := r) (k := k)
  · rw [hp,read_lift]
  · intro n hn
    have m (f : Perm Sample) (hf : Renaming f (block r k)) : f ω n = ω n :=
      congrFun (hf.1 ω) ⟨n,hn⟩
    rw [m g h,m (lift p) (renames p)]

/-- This equivalence preserves composition. It is independent of the prime and question. -/
def actionIso (r k : ℕ) : Perm (Words r k) ≃* localGroup r k where
  toFun := supported
  invFun := induced
  left_inv p := by
    apply Equiv.ext
    intro w
    change read r k (lift p (point w)) = p w
    rw [read_lift,inhabit]
  right_inv g := Subtype.ext (lift_unique g.val g.property (induced g)
    (fun ω => (induce_read g ω).symm)).symm
  map_mul' p q := by
    apply Subtype.ext
    apply Eq.symm
    apply lift_unique _ ((renames p).mul (renames q))
    intro ω
    simp

end FourChannels.Marked
