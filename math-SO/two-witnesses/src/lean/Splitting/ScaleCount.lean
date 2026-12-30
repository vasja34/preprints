import Splitting.Guard
namespace Splitting.Actions.Witness
open ActionLaw Cutoffs
variable {n b h r : Nat} {p : Int}

/-- The translation is evaluated on the original domains of actions. -/
def Translated (p : Int) (a : Bool → Int) (h : Nat) (P : Profile) :=
  ∃ n, ∃ q : Body n, P = prof p a h (translation q)

def scalarQuestion (k : Int) : Body 1 :=
  .both (.neg (.eqn (.var 0) .zero))
    (.eqn (.mul (.var 0) (.var 0)) (.lin k 0 (.var 0) .zero))

theorem reads (p k : Int) (b : Nat) (hk : k ≠ 0) :
    scalarHolds p b (scalarQuestion k) ↔ p^b ∣ k := by
  constructor
  · rintro ⟨v,H,q⟩
    obtain ⟨u,e,d⟩ := H 0
    simp [scalarQuestion,sat,eval,e,forkScalar,sixMul,forkLinear] at q
    have eq : u = k := Int.eq_of_mul_eq_mul_right q.1 q.2
    exact eq ▸ d
  · intro d
    exact ⟨fun _ => forkScalar k,fun _ => ⟨k,rfl,d⟩,by
      simp [scalarQuestion,sat,eval,forkScalar,sixMul,forkLinear,hk]⟩

theorem reads_depth (pr : PrimeBlock p) :
    p^b ∣ p^r ↔ b ≤ r := by
  refine ⟨fun d => ?_,power_le p⟩
  by_cases le : b ≤ r
  · exact le
  have e := Int.dvd_trans (power_le p (show r+1 ≤ b by omega)) d
  rw [Int.pow_succ] at e
  have hp : p^r ≠ 0 := Int.pow_ne_zero pr.nz
  exact False.elim (pr.not_one (Int.dvd_of_mul_dvd_mul_left hp (by simpa using e)))

theorem depth_only (p : Int) (a : Bool → Int) (h : Nat) (q : Body n) :
    ∃ r, r ≤ h ∧ prof p a h (translation q) = cut (r,r) := by
  let F (i : Nat) := 0 < i ∧ i ≤ h ∧ scalarHolds p i q
  have step : ∀ i j, 0 < i → i ≤ j → F j → F i := by
    rintro i j pos ij ⟨_,hj,v,ok,t⟩
    refine ⟨pos,by omega,v,fun k => ?_,t⟩
    obtain ⟨u,e,d⟩ := ok k
    exact ⟨u,e,Int.dvd_trans (power_le p ij) d⟩
  obtain ⟨r,hr,eq⟩ := interval F step h (fun i t => ⟨t.1,t.2.1⟩)
  refine ⟨r,hr,?_⟩
  funext s i
  apply propext
  simpa only [F,prof,guarded,cut,ite_self] using eq i

theorem translated_count (pr : PrimeBlock p) (a : Bool → Int) (h : Nat) :
    ∃ L : List Profile, L.Nodup ∧ L.length = h+1 ∧
      (∀ P, P ∈ L ↔ Translated p a h P) := by
  let f (r : Nat) := cut (r,r)
  have inj : Function.Injective f := by
    intro x y e
    exact congrArg Prod.fst (cut_injective e)
  refine ⟨(List.range (h+1)).map f,keep_nodup inj List.nodup_range,by simp,?_⟩
  intro P
  rw [List.mem_map]
  constructor
  · rintro ⟨r,l,rfl⟩
    have rh := List.mem_range.mp l
    refine ⟨1,scalarQuestion (p^r),?_⟩
    funext s i
    apply propext
    simp only [prof,guarded,reads _ _ _ (Int.pow_ne_zero pr.nz),reads_depth pr,f,cut,ite_self]
    omega
  · rintro ⟨n,q,rfl⟩
    obtain ⟨r,rh,e⟩ := depth_only p a h q
    exact ⟨r,List.mem_range.mpr (by omega),e.symm⟩

theorem at_twenty_seven :
    ∃ T U V : List Profile, T.Nodup ∧ U.Nodup ∧ V.Nodup ∧
    T.length = 4 ∧ U.length = 8 ∧ V.length = 10 ∧
    (∀ P, P ∈ T ↔ Translated 3 branch 3 P) ∧
    (∀ P, P ∈ U ↔ Exact 1 3 branch 3 P) ∧
    (∀ P, P ∈ V ↔ Exact 2 3 branch 3 P) ∧
    (∀ P, P ∈ V ↔ AnyArity 3 branch 3 P) := by
  obtain ⟨T,t,lt,et⟩ := translated_count three branch 3
  obtain ⟨U,V,u,v,lu,lv,eu,ev,em⟩ := all_heights_at_three 3 (by decide)
  exact ⟨T,U,V,t,u,v,lt,lu,lv,et,eu,ev,em⟩
end Splitting.Actions.Witness
