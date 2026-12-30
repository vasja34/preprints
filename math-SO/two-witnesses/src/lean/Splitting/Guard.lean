import Splitting.WitnessSpectrum
import Splitting.Scale
namespace Splitting.Actions.Witness
open ActionLaw
variable {n : Nat}

def scaleView (T : SixMatrix) : Scale.Matrix := ⟨T.x,T.y,T.z,T.w⟩
def scaleBack (T : Scale.Matrix) : SixMatrix := ⟨T.xx,T.xy,T.yx,T.yy⟩
def domain (p a : Int) (b : Nat) := Scale.Family (p^b) (Scale.normal 0 (-p*a) 0)

theorem world_domain (p a : Int) (b : Nat) (T : SixMatrix) :
    World p a b T ↔ domain p a b (scaleView T) := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨T.w,T.z,⟨x,y,0,0⟩,?_⟩
    simp [scaleView,Scale.mix,Scale.linear,Scale.add,Scale.scalar,Scale.scale,Scale.normal]
    grind
  · rintro ⟨r,t,V,h⟩
    simp [scaleView,Scale.mix,Scale.linear,Scale.add,Scale.scalar,Scale.scale,Scale.normal] at h
    exact ⟨⟨V.xx-V.yy,by grind⟩,⟨V.xy+p*a*V.yx,by grind⟩⟩

def firstSlot (i : Fin n) : Fin (n+n+1) := ⟨i.val,by omega⟩
def extraSlot (i : Fin n) : Fin (n+n+1) := ⟨n+i.val,by omega⟩
def shared (n : Nat) : Fin (n+n+1) := ⟨n+n,by omega⟩

def pack (V Q : Fin n → SixMatrix) (P : SixMatrix) (i : Fin (n+n+1)) :=
  if l : i.val < n then V ⟨i.val,l⟩ else
    if r : i.val < n+n then Q ⟨i.val-n,by omega⟩ else P

theorem pack_first (V Q : Fin n → SixMatrix) (P : SixMatrix) (i : Fin n) :
    pack V Q P (firstSlot i) = V i := by simp [pack, firstSlot]
theorem pack_extra (V Q : Fin n → SixMatrix) (P : SixMatrix) (i : Fin n) :
    pack V Q P (extraSlot i) = Q i := by simp [pack, extraSlot];omega
theorem pack_shared (V Q : Fin n → SixMatrix) (P : SixMatrix) :
    pack V Q P (shared n) = P := by simp [pack, shared];omega

def shiftE : Expr n → Expr (n+n+1)
  | .var i => .var (firstSlot i)
  | .zero => .zero
  | .lin a b x y => .lin a b (shiftE x) (shiftE y)
  | .mul x y => .mul (shiftE x) (shiftE y)

def shiftB : Body n → Body (n+n+1)
  | .eqn x y => .eqn (shiftE x) (shiftE y)
  | .neg q => .neg (shiftB q)
  | .both q r => .both (shiftB q) (shiftB r)

theorem shift_eval (v : Fin (n+n+1) → SixMatrix) (x : Expr n) :
    eval v (shiftE x) = eval (fun i => v (firstSlot i)) x := by
  induction x <;> simp_all [eval,shiftE]

theorem shift_sat (v : Fin (n+n+1) → SixMatrix) (q : Body n) :
    sat v (shiftB q) ↔ sat (fun i => v (firstSlot i)) q := by
  induction q <;> simp_all [sat,shiftB,shift_eval]

def gate (i : Fin n) : Body (n+n+1) :=
  let X : Expr (n+n+1) := .var (firstSlot i)
  let P : Expr (n+n+1) := .var (shared n)
  let Q : Expr (n+n+1) := .var (extraSlot i)
  let C : Expr (n+n+1) := .lin 1 (-1) (.mul P Q) (.mul Q P)
  let W : Body (n+n+1) := .both (.neg (.eqn C .zero))
    (.both (.eqn (.mul X P) (.mul P X)) (.both (.eqn (.mul X Q) (.mul Q X))
       (.eqn (.mul X X) (.mul C C))))
  .neg (.both (.neg (.eqn X .zero)) (.neg W))

theorem gate_iff (v : Fin (n+n+1) → SixMatrix) (i : Fin n) :
    sat v (gate i) ↔
      scaleView (v (firstSlot i)) = Scale.zero ∨
      Scale.Witness (scaleView (v (firstSlot i))) (scaleView (v (shared n))) (scaleView (v (extraSlot i))) := by
  have eq (A B : SixMatrix) : A = B ↔ scaleView A = scaleView B :=
    ⟨congrArg scaleView,fun h => congrArg scaleBack h⟩
  have bracket (P Q : SixMatrix) :
      forkLinear 1 (-1) (sixMul P Q) (sixMul Q P) =
        scaleBack (Scale.bracket (scaleView P) (scaleView Q)) := by
    simp [scaleView,scaleBack,Scale.bracket,Scale.mul,Scale.sub,sixMul,forkLinear,Int.sub_eq_add_neg]
  simp only [gate,sat,eval,bracket,eq]
  unfold Scale.Witness
  change (¬ (¬ _ ∧ ¬ _)) ↔ _
  exact Classical.not_and_iff_not_or_not.trans (by simp; rfl)

def checkAll : List (Fin n) → Body (n+n+1)
  | [] => .eqn .zero .zero
  | i :: rest => .both (gate i) (checkAll rest)

theorem all_iff (v : Fin (n+n+1) → SixMatrix) (l : List (Fin n)) :
    sat v (checkAll l) ↔ ∀ i ∈ l, sat v (gate i) := by
  induction l <;> simp_all [checkAll,sat]

def translation (q : Body n) : Body (n+n+1) :=
  .both (checkAll (List.finRange n)) (shiftB q)

def scalarHolds (p : Int) (b : Nat) (q : Body n) :=
  ∃ V, (∀ i : Fin n, ∃ u, V i = forkScalar u ∧ p^b ∣ u) ∧ sat V q

/-- The guard is an actual formula. It has exactly one common P for the whole tuple. -/
theorem guarded (p a : Int) (b : Nat) (q : Body n) :
    Holds p a b (translation q) ↔ scalarHolds p b q := by
  have test := Scale.internal_test_iff (p^b) 0 (-p*a) 0
  have uni := Scale.uniform_first (p^b) 0 (-p*a) 0
  constructor
  · rintro ⟨v,w,ng,h⟩
    refine ⟨fun i => v (firstSlot i),?_,(shift_sat v q).mp h⟩
    intro i
    have tv := (gate_iff v i).mp ((all_iff v _).mp ng i (List.mem_finRange i))
    have xt : Scale.Test (domain p a b) (scaleView (v (firstSlot i))) := by
      rcases tv with z|k
      · exact Or.inl z
      · exact Or.inr ⟨_,_,(world_domain ..).mp (w (shared n)),
          (world_domain ..).mp (w (extraSlot i)),k⟩
    obtain ⟨u,eq,d⟩ := (test _).mp ⟨(world_domain ..).mp (w (firstSlot i)),xt⟩
    exact ⟨u,congrArg scaleBack eq,d⟩
  · rintro ⟨v,hv,h⟩
    let N := Scale.normal 0 (-p*a) 0
    have tx (i : Fin n) : domain p a b (scaleView (v i)) ∧
        Scale.Test (domain p a b) (scaleView (v i)) := by
      obtain ⟨u,eq,d⟩ := hv i
      exact (test _).mpr ⟨u,congrArg scaleView eq,d⟩
    have aux (i : Fin n) : ∃ Q, domain p a b Q ∧ (scaleView (v i) = Scale.zero ∨
        Scale.Witness (scaleView (v i)) N Q) := by
      rcases (uni.2 _).mp (tx i).2 with z|⟨Q,hq,hw⟩
      · exact ⟨N,uni.1,Or.inl z⟩
      · exact ⟨Q,hq,Or.inr hw⟩
    let Q (i : Fin n) := Classical.choose (aux i)
    have hq (i : Fin n) := Classical.choose_spec (aux i)
    let V := pack v (fun i => scaleBack (Q i)) (scaleBack N)
    refine ⟨V,?_,(all_iff V _).mpr ?_,(shift_sat V q).mpr ?_⟩
    · intro j
      apply (world_domain ..).mpr
      unfold V pack
      split
      · exact (tx _).1
      · split
        · exact (hq _).1
        · exact uni.1
    · intro i _
      apply (gate_iff V i).mpr
      simp only [V,pack_first,pack_extra,pack_shared]
      exact (hq i).2
    · simpa only [V,pack_first] using h
end Splitting.Actions.Witness
