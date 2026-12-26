module

public import SmithLayers.Primitive

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

abbrev Sites (m : ℕ) := ↥(range m)
def bits {m : ℕ} (S : Mask) : Word (Sites m) := fun i => decide (i.val ∈ S)
def read {m : ℕ} (w : Word (Sites m)) := (range m).attach.filter fun i => w i = true
def marks {m : ℕ} (w : Word (Sites m)) := (read w).image Subtype.val

variable {m n : ℕ}

theorem marks_mem {w : Word (Sites m)} {i : ℕ} :
    i ∈ marks w ↔ ∃ h : i ∈ range m, w ⟨i,h⟩ = true := by
  simp only [marks, read, mem_image,mem_filter, mem_attach,true_and]
  constructor
  · rintro ⟨⟨j,h⟩,p,rfl⟩
    exact ⟨h,p⟩
  rintro ⟨h,p⟩
  exact ⟨⟨i,h⟩,p,rfl⟩

theorem marks_sub (w : Word (Sites m)) : marks w ⊆ range m :=
  fun _ h => (marks_mem.mp h).choose

theorem read_bits {S : Mask} (s : S ⊆ range m) : marks (bits (m:=m) S) = S := by
  ext i
  simp only [marks_mem,bits,decide_eq_true_eq]
  exact ⟨fun h => h.choose_spec, fun h => ⟨s h,h⟩⟩

theorem bits_read (w : Word (Sites m)) : bits (marks w) = w := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [bits,decide_eq_true_eq,marks_mem]
  exact ⟨fun h => h.choose_spec,fun h => ⟨i.property,h⟩⟩

theorem flip_marks (w : Word (Sites m)) :
    marks (opposite w) = range m \ marks w := by
  ext i
  simp only [mem_sdiff, marks_mem,opposite,Bool.not_eq_true']
  by_cases h : i ∈ range m <;> simp [h]

theorem bits_order {S T : Mask} (s : S ⊆ range m) :
    bits (m:=m) S ≤ bits T ↔ S ⊆ T := by
  simp only [Pi.le_def, Bool.le_iff_imp, bits, decide_eq_true_eq]
  exact ⟨fun h i p => h ⟨i,s p⟩ p, fun h _ p => h p⟩

theorem marks_mono {w v : Word (Sites m)} (e : w ≤ v) : marks w ⊆ marks v := by
  rw [← bits_order (marks_sub w),bits_read,bits_read]
  exact e

theorem bits_flip (S : Mask) :
    opposite (bits (m:=m) S) = bits (range m \ S) := by
  funext i
  simp [bits,opposite,i.property]

abbrev Pos (n : ℕ) := Option (Sites (2*(n+1)))
abbrev HeavyWord (n : ℕ) := Word (Pos n)
def make (n : ℕ) (a : Bool) (S : Mask) : HeavyWord n := fun i => i.elim a (bits S)
def leaves (w : HeavyWord n) := marks (fun i => w (some i))
def weight (w : HeavyWord n) := (if w none then n+1 else 0) + (leaves w).card

theorem leaves_sub (w : HeavyWord n) : leaves w ⊆ lights n := marks_sub _

theorem leaves_make (a : Bool) {S : Mask} (s : S ⊆ lights n) :
    leaves (make n a S) = S := read_bits s

theorem weight_make (a : Bool) {S : Mask} (s : S ⊆ lights n) :
    weight (make n a S) = (if a then n+1 else 0) + S.card := by
  rw [weight, leaves_make a s]
  rfl

theorem recover (w : HeavyWord n) : make n (w none) (leaves w) = w := by
  funext i
  cases i with
  | none => rfl
  | some i => exact congrFun (bits_read (m:=2*(n+1)) (fun j => w (some j))) i

theorem weight_flip (w : HeavyWord n) :
    weight w + weight (opposite w) = 3*(n+1) := by
  have e : leaves (opposite w) = lights n \ leaves w := flip_marks _
  rw [weight,weight,e,card_sdiff_of_subset (leaves_sub w)]
  have b := card_le_card (leaves_sub w)
  simp only [lights,card_range,opposite] at b ⊢
  have h : ∀ a : Bool, (if a then n+1 else 0) + (leaves w).card +
      ((if !a then n+1 else 0) + (2*(n+1) - (leaves w).card)) = 3*(n+1) := by
    intro a
    cases a <;> simp <;> omega
  exact h _

theorem make_order (a b : Bool) {S T : Mask} (s : S ⊆ lights n) :
    make n a S ≤ make n b T ↔ a ≤ b ∧ S ⊆ T := by
  refine ⟨fun e => ⟨e none,(bits_order s).mp (fun i => e (some i))⟩,?_⟩
  rintro ⟨u,v⟩ (_|i)
  · exact u
  · exact (bits_order s).mpr v i

theorem make_flip (a : Bool) (S : Mask) :
    opposite (make n a S) = make n (!a) (lights n \ S) := by
  funext i
  cases i with
  | none => rfl
  | some i => exact congrFun (bits_flip S) i

theorem weight_mono {w v : HeavyWord n} (h : w ≤ v) : weight w ≤ weight v := by
  have c : leaves w ⊆ leaves v := marks_mono (fun i => h (some i))
  apply Nat.add_le_add _ (card_le_card c)
  have r := Bool.le_iff_imp.mp (h none)
  split_ifs <;> simp_all


end SmithLayers.Tensor
