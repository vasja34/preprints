import Observations.Periods
import Observations.Dot

/-! The comparison uses the full matrix action on an explicitly enumerated
free quotient. The index zero denotes the zero subgroup. -/
namespace Observations.Ideals
open Observations.Tables

theorem principal {H : Int → Prop} (z : H 0)
    (sub : ∀ x y, H x → H y → H (x-y)) (mul : ∀ x t, H x → H (x*t)) :
    ∃ a : Nat, ∀ n : Int, H n ↔ (a:Int) ∣ n := by
  by_cases h : ∃ n : Nat, 0 < n ∧ H n
  · obtain ⟨a,⟨ha,p⟩,l⟩ := least_witness h
    refine ⟨a,fun n => ⟨fun u => ?_,fun ⟨t,e⟩ => e ▸ mul _ t p⟩⟩
    let r := n % (a:Int)
    have b : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have c : r < a := Int.emod_lt_of_pos _ (by omega)
    have e : r + (a:Int) * (n/a) = n := Int.emod_add_mul_ediv _ _
    have s := sub n _ u (mul _ (n/a) p)
    by_cases y : r = 0
    · exact ⟨n/a,by omega⟩
    have l' := l r.toNat ⟨by omega,by rw [show (r.toNat:Int) = n-a*(n/a) by omega]; exact s⟩
    omega
  refine ⟨0, fun n => ?_⟩
  simp only [Int.natCast_zero, Int.zero_dvd]
  refine ⟨fun p => ?_,fun e => e ▸ z⟩
  by_cases l : 0 < n
  · exact False.elim (h ⟨n.toNat,by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact p⟩)
  by_cases g : n < 0
  · exact False.elim (h ⟨(-n).toNat,by omega,by rw [show ((-n).toNat:Int)=0-n by omega]; exact sub _ _ z p⟩)
  omega

variable {ι : Type} [DecidableEq ι]
def block (a : Nat) (x : ι → Int) := ∀ i, (a:Int) ∣ x i
def axis (i : ι) (n : Int) (j : ι) := n * unitAt i j

structure Stable (H : (ι → Int) → Prop) : Prop where
  zero : H (fun _ => 0)
  add : ∀ x y, H x → H y → H (fun i => x i + y i)
  sub : ∀ x y, H x → H y → H (fun i => x i - y i)
  scale : ∀ x t, H x → H (fun i => x i * t)
  send : ∀ x i j, H x → H (axis i (x j))

variable {H : (ι → Int) → Prop} {s : List ι} {a b : Nat}

theorem axis_mem (a : Nat) (i : ι) : block a (axis i a) :=
  fun _ => Int.dvd_mul_right _ _

theorem closure (a : Nat) : Stable (block a (ι:=ι)) where
  zero _ := Int.dvd_zero _
  add _ _ u v i := Int.dvd_add (u i) (v i)
  sub _ _ u v i := Int.dvd_sub (u i) (v i)
  scale _ _ u i := Int.dvd_mul_of_dvd_left (u i)
  send _ _ j u _ := Int.dvd_mul_of_dvd_left (u j)

theorem order (i : ι) : (∀ x : ι → Int, block b x → block a x) ↔ a ∣ b := by
  constructor
  · intro e
    have h := e _ (axis_mem b i) i
    simpa [axis,unitAt,Int.natCast_dvd_natCast] using h
  exact fun d _ h j => Int.dvd_trans (Int.natCast_dvd_natCast.mpr d) (h j)

theorem reassemble (S : Stable H) (x : ι → Int) (ok : ∀ i, H (axis i (x i))) (l : List ι) :
    H (fun j => dot l x (unitAt j)) := by
  induction l with
  | nil => exact S.zero
  | cons i l ih =>
    have r : (fun j => dot (i::l) x (unitAt j)) =
        fun j => axis i (x i) j + dot l x (unitAt j) := by
      funext j
      simp [axis,dot,total_cons,unitAt,eq_comm]
    rw [r]
    exact S.add _ _ (ok i) ih

theorem classify (i : ι) (d : s.Nodup) (all : ∀ j, j ∈ s) :
    Stable H ↔ ∃ a : Nat, H = block a := by
  constructor
  · intro S
    have z : H (axis i 0) := by unfold axis; simpa using S.zero
    have sub (x y : Int) (u : H (axis i x)) (v : H (axis i y)) : H (axis i (x-y)) := by
      unfold axis
      simpa [axis,Int.sub_mul] using S.sub _ _ u v
    have mul (x t : Int) (u : H (axis i x)) : H (axis i (x*t)) := by
      unfold axis
      simpa [axis,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using S.scale _ t u
    obtain ⟨a,p⟩ := principal z sub mul
    refine ⟨a,funext fun x => propext ⟨fun h j => (p _).mp (S.send x i j h),fun h => ?_⟩⟩
    have ok (j : ι) : H (axis j (x j)) := by
      simpa [axis,unitAt] using S.send _ j i ((p _).mpr (h j))
    have e : (fun j => dot s x (unitAt j)) = x := funext (fun j => dot_unit d (all j) x)
    rw [← e]
    exact reassemble S x ok s
  rintro ⟨a,rfl⟩
  exact closure a

def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p

theorem prime_interval (i : ι) (d : s.Nodup) (all : ∀ j, j ∈ s) {p : Nat} (g : 1 < p) :
    Prime p ↔ ∀ H : (ι → Int) → Prop, Stable H → (∀ x, block p x → H x) →
      H = block 1 ∨ H = block p := by
  constructor
  · intro hp H h c
    obtain ⟨a,rfl⟩ := (classify i d all).mp h
    exact (hp.2 a ((order i).mp c)).imp (congrArg _) (congrArg _)
  intro h
  refine ⟨g,fun a l => ?_⟩
  have uniq {a b : Nat} (e : block a (ι:=ι) = block b) : a = b :=
    Nat.dvd_antisymm ((order i).mp (by rw [e]; exact fun _ h => h))
      ((order i).mp (by rw [e]; exact fun _ h => h))
  exact (h _ (closure a) ((order i).mpr l)).imp uniq uniq

theorem powers {p : Nat} (hp : Prime p) (j a : Nat) :
    a ∣ p^j ↔ ∃ u, u ≤ j ∧ a = p^u := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.dvd_mul]
    constructor
    · rintro ⟨b,c,h,l,rfl⟩
      obtain ⟨u,d,rfl⟩ := (ih b).mp h
      rcases hp.2 c l with rfl | rfl
      · exact ⟨u,by omega,Nat.mul_one _⟩
      exact ⟨u+1,by omega,(Nat.pow_succ _ u).symm⟩
    rintro ⟨u,h,rfl⟩
    by_cases l : u ≤ j
    · exact ⟨_,1,(ih _).mpr ⟨u,l,rfl⟩,Nat.one_dvd _,Nat.mul_one _⟩
    have : u=j+1 := by omega
    exact ⟨p^j,p,Nat.dvd_refl _,Nat.dvd_refl _,by rw [this,Nat.pow_succ]⟩

end Observations.Ideals
