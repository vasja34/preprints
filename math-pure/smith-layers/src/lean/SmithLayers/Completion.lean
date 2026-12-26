module

public import SmithLayers.Intervals

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

/-- Exactly the closed objects whose individual thickenings have presentations. -/
def Covered (D : Data) (p : Nat.Primes) (J : Type) [Fintype J] :=
  {Q : (D.T p).Sub J // Q ∈ (D.T p).C J ∧
    ∀ n, ∃ X : Input D J, value p X = Q ⊔ floorAt D p J n}

namespace Strict
variable {D E : Data} (h : Arithmetic D) (p : Nat.Primes) (g : Arithmetic E) (f : Strict D E)
  (a : f.agrees p) {J : Type} [Fintype J] [DecidableEq J] (X Y : Input D J)

variable (Q R : Covered D p J)

def stage (Q : Covered D p J) (n : ℕ) := Q.val ⊔ floorAt D p J n
def chooseAt (Q : Covered D p J) (n : ℕ) := (Q.property.2 n).choose
def atTarget (f : Strict D E) (Q : Covered D p J) (n : ℕ) :=
  value p (f.push (chooseAt p Q n))
def Respects (f : Strict D E) (Q : Covered D p J) (R : Covered E p J) :=
  ∀ n (X : Input D J), value p X = stage p Q n → value p (f.push X) = stage p R n

omit [DecidableEq J] in
theorem chosen (n : ℕ) : value p (chooseAt p Q n) = stage p Q n :=
  (Q.property.2 n).choose_spec

omit [DecidableEq J] in
theorem by_stage : (D.T p).rel Q.val R.val =
    ⨆ n, (D.T p).rel (stage p Q n) (stage p R n) := by
  rw [(D.T p).rel_eq_iSup_rel_sup_scale _ Q.property.1 _ R.property.1]
  apply iSup_congr
  intro n
  unfold stage floorAt
  rw [sup_assoc,(D.T p).rel_identity,directed_join]

omit [DecidableEq J] in
theorem ext_stage (e : ∀ n, stage p Q n = stage p R n) : Q = R := by
  apply Subtype.ext
  apply le_antisymm <;> apply (D.T p).strict <;> rw [by_stage] <;>
    exact le_antisymm (iSup_le fun n => by rw [e]; exact ((D.T p).rel_eq_zero_of_le le_rfl).le) bot_le

omit [DecidableEq J] in
theorem unique_limit {Z V : Covered E p J} (z : Respects p f Q Z) (v : Respects p f Q V) :
    Z = V := by
  exact ext_stage p Z V fun n => (z n _ (chosen p Q n)).symm.trans (v n _ (chosen p Q n))

include h g a

theorem targets (m n : ℕ) (e : m ≤ n) :
    atTarget p f Q n ⊔ floorAt E p J m = atTarget p f Q m := by
  have k : value p (add (chooseAt p Q n) (level D p J m)) = value p (chooseAt p Q m) := by
    rw [value_add h,chosen,level_value h,chosen,stage,stage,sup_assoc,sup_eq_right.mpr (deeper h p e)]
  have c := independent h p g f a _ _ k
  rw [add_push,value_add g,level_push,level_value g] at c
  exact c

theorem extension : ∃! Z : Covered E p J, Respects p f Q Z := by
  have l (n : ℕ) : atTarget p f Q n ∈ (E.T p).L J := by
    have c := (E.T p).sup_scale_mem_L (n : ℝ) _ (value_closed g p (f.push (chooseAt p Q n)))
    change atTarget p f Q n ⊔ floorAt E p J n ∈ _ at c
    rwa [targets h p g f a Q n n le_rfl] at c
  obtain ⟨Z,c,e⟩ := (E.T p).limit (atTarget p f Q) l
    (fun n => (targets h p g f a Q n (n+1) (Nat.le_succ n)).symm)
  let Z' : Covered E p J := ⟨Z,c,fun n => ⟨f.push (chooseAt p Q n),(e n).symm⟩⟩
  have r : Respects p f Q Z' := by
    intro n X u
    exact (independent h p g f a X _ (u.trans (chosen p Q n).symm)).trans (e n).symm
  exact ⟨Z',r,fun _ t => unique_limit p f Q t r⟩

def send (h : Arithmetic D) (g : Arithmetic E) (a : f.agrees p) (Q : Covered D p J) :=
  (extension h p g f a Q).exists.choose

theorem respects : Respects p f Q (send p f h g a Q) :=
  (extension h p g f a Q).exists.choose_spec

theorem isometry : (D.T p).rel Q.val R.val =
    (E.T p).rel (send p f h g a Q).val (send p f h g a R).val := by
  rw [by_stage,by_stage]
  apply iSup_congr
  intro n
  rw [← respects h p g f a Q n _ (chosen p Q n),← respects h p g f a R n _ (chosen p R n),
    ← chosen,← chosen,transfer h p g f a]
end Strict

namespace Strict
variable {D E : Data} (h : Arithmetic D) (p : Nat.Primes) (g : Arithmetic E) (f : Strict D E)
  (a : f.agrees p) {J : Type} [Fintype J] [DecidableEq J] (X Y : Input D J)

variable (Q R : Covered D p J)

def InverseOn (f : Strict D E) (b : Strict E D) :=
  ∀ {A : Type} [Fintype A] (S : D.q.M.Sub A), b.app (f.app S) = S

variable (b : Strict E D) (l : InverseOn f b) (r : InverseOn b f)

include a r in
theorem backwards : b.agrees p := by
  intro A B _ _ t S
  have e := (a t (b.app S)).symm
  rwa [r S] at e

include h g a

include l in
theorem undo (e : b.agrees p) : send p b g h e (send p f h g a Q) = Q := by
  apply ext_stage
  intro n
  rw [← respects g p h b e _ n _ (respects h p g f a Q n _ (chosen p Q n)),← chosen p Q]
  unfold push
  dsimp
  rw [l]

include l r in
def iso (h : Arithmetic D) (p : Nat.Primes) (g : Arithmetic E) (f : Strict D E)
    (a : f.agrees p) (b : Strict E D) (l : InverseOn f b) (r : InverseOn b f) :
    Covered D p J ≃ Covered E p J where
  toFun := send p f h g a
  invFun := send p b g h (backwards p f a b r)
  left_inv Q := undo h p g f a Q b l _
  right_inv Q := undo g p h b (backwards p f a b r) Q f r a

theorem unique_extension : ∃! u : Covered D p J → Covered E p J,
    ∀ W, Respects p f W (u W) := by
  refine ⟨send p f h g a,respects h p g f a,?_⟩
  intro u e
  exact funext fun A => unique_limit p f A (e A) (respects h p g f a A)
end Strict

end SmithLayers.Observer
