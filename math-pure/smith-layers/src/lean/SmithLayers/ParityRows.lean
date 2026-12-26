module

public import SmithLayers.Normalization
public import SmithLayers.Lattice

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral Finset
open scoped ENNReal

open Pascal
variable {n a h k : ℕ}

theorem binary {R : Type} [CommSemiring R] [CharP R 2] (X : R) (a : ℕ) :
    (1+X)^(2^a) = 1 + X^(2^a) := by
  simpa using add_pow_expChar_pow (1:R) X 2 a

theorem even_inner (e : 2^a = n) (b : 3 ≤ n) (u : 0 < k) (v : k < n) :
    2 ∣ n.choose k := by
  have t : 0 < a := by by_contra! h; rw [show a=0 by omega,pow_zero] at e;omega
  have z := (prime_test (show 1<n by omega) Nat.prime_two).mpr ⟨a,t,e⟩
  exact dvd_trans z (gcd_dvd (mem_Icc.mpr ⟨u,by omega⟩))

theorem near (e : 2^a = n) (b : 3 ≤ n) (l : h < n) :
    (n+h).choose h ≡ 1 [MOD 2] := by
  have t : 0 < a := by by_contra! m;rw [show a=0 by omega,pow_zero] at e;omega
  have z := (prime_test (show 1<n by omega) Nat.prime_two).mpr ⟨a,t,e⟩
  simpa using row_mod (a:=h) l z

theorem far (e : 2^a = n) (b : 3 ≤ n) : 2 ∣ (n+n).choose n := by
  have t := ends (a:=n) (k:=n) (by omega) (fun i h l => even_inner e b h l)
  rw [Nat.choose_self] at t
  exact Nat.modEq_zero_iff_dvd.mp (t.trans (by decide))

def detect : Triple →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x => (x.2.1 : ZMod 2) - (x.2.2 : ZMod 2))
    (by intro x y; simp; abel)

theorem same (e : 2^a = n) (b : 3 ≤ n) {d : ℕ} (l : 1 < d) :
    detect (pairTail n d) = 0 := by
  have x := near (h:=n+1-d) e b (by omega)
  have v := (ZMod.natCast_eq_natCast_iff _ _ _).mpr x
  rw [pairTail,map_add,map_nsmul,nsmul_eq_mul,v,Nat.cast_one,one_mul]
  decide

theorem modulo_two (e : 2^a = n) (b : 3 ≤ n) (x : Triple) (h : x ∈ generators n) :
    (x.2.1 : ZMod 2) = (x.2.2 : ZMod 2) := by
  suffices detect x = 0 from sub_eq_zero.mp this
  rcases h with ⟨d,y,_,rfl⟩ | ⟨j,d,p,q,s,rfl⟩
  · rw [emptyVector,map_add,map_nsmul,map_nsmul,show detect axisX = 0 by decide,
      smul_zero,zero_add]
    by_cases l : 1 < d
    · rw [same e b l,smul_zero]
    rw [show d=1 by omega,Nat.choose_one_right,nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _),zero_mul]
  rw [otherVector,map_sub,map_nsmul,map_nsmul,same e b (by omega),smul_zero]
  by_cases l : 1 < j
  · rw [same e b l,smul_zero,sub_zero]
  rw [show j=1 by omega,Nat.add_sub_cancel,nsmul_eq_mul,
    (ZMod.natCast_eq_zero_iff _ _).mpr (even_inner e b (by omega) (by omega)),zero_mul,sub_zero]

theorem six_nine : baseEntries 5 = ![1,1,1] ∧ baseEntries 8 = ![3,3,6] := by decide

end SmithLayers.Weighted
