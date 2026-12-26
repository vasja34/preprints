module

public import SmithLayers.First

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

/-- Each intermediate input is again a rational presentation with the
same marked target. No oracle on local submodules appears as a field. -/
structure Input (D : Data) (J : Type) where
  vars : Type
  [fin : Fintype vars]
  out : Matrix J vars ℤ
  mark : D.q.M.Sub vars

attribute [instance] Input.fin

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

def add (X Y : Input D J) : Input D J :=
  ⟨X.vars ⊕ Y.vars, Matrix.fromCols X.out Y.out, X.mark.directSum Y.mark⟩

def advance (p : Nat.Primes) (X : Input D J) : Input D J :=
  ⟨X.vars ⊕ J, last X.vars J, equation D X.mark ⊤ X.out (disk p J)⟩

def value (p : Nat.Primes) (X : Input D J) := (D.sp p X.mark).map X.out
def measure (p : Nat.Primes) (X : Input D J) := reading D p X.out X.mark
def amount (p : Nat.Primes) (X : Input D J) (n : ℕ) :=
  (D.T p).rel (value p X) (floorAt D p J n)
def row (p : Nat.Primes) (X : Input D J) (i : ℕ) := measure p ((advance p)^[i] X)
def due (p : Nat.Primes) (X Y : Input D J) (i : ℕ) := row p (add X Y) i - row p Y i
def record (p : Nat.Primes) (X Y : Input D J) (n : ℕ) :=
  ∑ i ∈ Finset.range n, due p X Y i

variable (X Y : Input D J)

omit [DecidableEq J] in
theorem rel_left {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{0} R)
    {A B : M.Sub J} (e : A ≤ B) (C : M.Sub J) : M.rel A C ≤ M.rel B C := by
  have a := M.rel_bound_trans A B C
  rwa [M.rel_eq_zero_of_le e,zero_add] at a

omit [DecidableEq J] in
theorem rel_right {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{0} R)
    (C : M.Sub J) {A B : M.Sub J} (e : A ≤ B) : M.rel C B ≤ M.rel C A := by
  have a := M.rel_bound_trans C A B
  rwa [M.rel_eq_zero_of_le e,add_zero] at a

include h

omit [DecidableEq J] in
theorem value_add : value p (add X Y) = value p X ⊔ value p Y := by
  unfold value add
  dsimp
  rw [(h.places p).direct,Measure.map_sum]

omit [DecidableEq J] in
theorem value_closed : value p X ∈ (D.T p).C J :=
  (D.T p).map_mem_C _ _ ((h.places p).pure _).1

omit [DecidableEq J] in
theorem value_le : value p X ≤ (D.T p).o.pow J :=
  ((h.places p).image X.out X.mark).trans ((h.places p).pure _).2.1

theorem at_next : value p (advance p X) =
    (D.T p).o.pow J ⊓ (value p X).comap (disk p J) := by
  unfold value advance
  dsimp
  rw [equation_local h,sp_top h]

theorem divided : (D.T p).scale 1 (value p (advance p X)) =
    value p X ⊓ floorAt D p J 1 := by
  have r := step_scale h p (value_closed h p (advance p X)) 1
  rw [Nat.cast_one,pow_one] at r
  rw [← r,at_next h p X, disk,Sub.map_inf_comap,← step_floor h p,pow_one,inf_comm]

theorem advance_mono {X Y : Input D J} (e : value p X ≤ value p Y) :
    value p (advance p X) ≤ value p (advance p Y) := by
  rw [at_next h, at_next h]
  exact inf_le_inf_left _ (Sub.monotone_setoid (disk p J) e)

theorem increasing : value p X ≤ value p (advance p X) := by
  rw [at_next h]
  apply le_inf (value_le h p X)
  rw [← Sub.comap_submodule_iff]
  have t := step_scale h p (value_closed h p X) 1
  rw [pow_one] at t
  rw [disk,t]
  exact (D.T p).scale_le _ (Nat.cast_nonneg _) _ (value_closed h p X)

omit [DecidableEq J] in
theorem read_le {X Y : Input D J} (e : value p X ≤ value p Y) :
    measure p X ≤ measure p Y := by
  rw [measure,measure,first h,first h]
  exact rel_left _ e _

theorem history {X Y : Input D J} (e : value p X ≤ value p Y) (i : ℕ) :
    value p ((advance p)^[i] X) ≤ value p ((advance p)^[i] Y) := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact advance_mono h p ih

theorem ordered (i : ℕ) : row p Y i ≤ row p (add X Y) i :=
  read_le h p (history h p (by rw [value_add h p]; exact le_sup_right) i)

theorem readings_grow : Monotone (row p X) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [row, row,Function.iterate_succ_apply']
  exact read_le h p (increasing h p _)


end SmithLayers.Observer
