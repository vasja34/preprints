import SplitArithmetic.Decision

/-! When s is withheld, use ONE program on the union of all root
classes. D.s just witnesses nonemptiness of that union. -/
namespace SplitArithmetic.Cost
open Finset

def roots (D : Data) := (Ico (0:ℤ) D.m).filter (fun r => D.m ∣ poly D.t D.n r)
abbrev Index (D : Data) := ↥(roots D)

variable {D : Data} {T : Op} {H : ℕ}

theorem is_root (i : Index D) :
    (0 ≤ i.val ∧ i.val < D.m) ∧ D.m ∣ poly D.t D.n i.val := by
  simpa [roots] using i.property

def atRoot (i : Index D) : Data :=
  { D with s := i.val, start := (is_root i).1.1, stop := (is_root i).1.2, root := (is_root i).2 }

theorem normalized (i : Index D) : i.val % D.m = i.val :=
  Int.emod_eq_of_lt (is_root i).1.1 (is_root i).1.2

def broad (D : Data) (H : ℕ) (T : Op) :=
  permitted D.m T ∧ request D.t D.n T ∧ T.b.natAbs ≤ H

theorem union_promise : broad D H T ↔ ∃ i : Index D, promise (atRoot i) H T := by
  constructor
  · rintro ⟨a,b,z⟩
    have v : D.m ∣ poly D.t D.n T.d := by
      rw [← b.1,← b.2,show poly (trace T) (det T) T.d = -T.b*T.c by
        unfold trace det poly
        ring]
      exact dvd_mul_of_dvd_right a _
    have e : D.m ∣ T.d-T.d % D.m := Int.modEq_iff_dvd.mp (by
      change T.d % D.m % D.m = T.d % D.m
      simp)
    have h : T.d % D.m ∈ roots D := mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Int.emod_nonneg _ D.pos.ne',Int.emod_lt_of_pos _ D.pos⟩,(residue e).mp v⟩
    exact ⟨⟨_,h⟩,⟨a,b,e⟩,z⟩
  rintro ⟨i,⟨a,b,_⟩,z⟩
  exact ⟨a,b,z⟩

def toll (H : ℕ) (i : Index D) := (pool (atRoot i) H).card

def active (D : Data) (H : ℕ) : Finset (Index D) := univ.filter fun i => 0 < toll H i

def heavy (A : Finset (Index D)) (H : ℕ) (i : Index D) := A.filter fun j => toll H i ≤ toll H j

def budget (A : Finset (Index D)) (H : ℕ) :=
  A.sup fun i => toll H i + min (heavy A H i).card (A.card-1)

def covers (D : Data) (H : ℕ) (P : Program) (B : ℕ) :=
  ∀ i : Index D, charged (atRoot i) H P B

theorem belongs {i : Index D} : i ∈ active D H ↔ 0 < toll H i := by simp [active]

theorem principal (H : ℕ) {A : Finset (Index D)} {i : Index D} (h : i ∈ A) :
    i ∈ heavy A H i := mem_filter.mpr ⟨h,le_rfl⟩

def color (m : ℤ) (x : Key) := x.2 % m

theorem hue {i : Index D} {x : Key} (h : x ∈ pool (atRoot i) H) :
    color D.m x = i.val := by
  obtain ⟨p,r⟩ := x
  have b : D.m ∣ r-i.val := (listed.mp h).2.2.2.2.1
  have e : r % D.m = i.val % D.m := (Int.modEq_iff_dvd.mpr b).symm
  exact e.trans (normalized i)

theorem public_root (i : Index D) (h : 1 ≤ H) :
    promise (atRoot i) H (base (atRoot i)) :=
  ⟨(starting _).1,by simpa [base,candidate] using h⟩

theorem for_all {P : Program} {B : ℕ} : covers D H P B ↔
    ∀ T, broad D H T → (∃ L b, Run D.m T P [] L b) ∧
      ∀ L b, Run D.m T P [] L b → (b = true ↔ reachAll T up) ∧ paid L ≤ B := by
  constructor
  · intro h T a
    obtain ⟨i,v⟩ := union_promise.mp a
    exact ⟨((h i).1 T v).1,fun L b s => ⟨((h i).1 T v).2 L b s,(h i).2 T v L b s⟩⟩
  intro h i
  have g (T) (v : promise (atRoot i) H T) := h T (union_promise.mpr ⟨i,v⟩)
  exact ⟨fun T v => ⟨(g T v).1,fun L b s => ((g T v).2 L b s).1⟩,
    fun T v L b s => ((g T v).2 L b s).2⟩

end SplitArithmetic.Cost
