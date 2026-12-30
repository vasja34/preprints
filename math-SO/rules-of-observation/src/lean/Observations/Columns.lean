import Observations.Elimination
import Observations.Words

/-! One prescribed nonempty split for each of finitely many types. The
input ordering is the order of coordinates, with no repeated coordinates. -/
namespace Observations.Tables
variable {α : Type}

structure Book (α : Type) where
  nodes : List α
  nodup : nodes.Nodup
  all : ∀ x, x ∈ nodes
  first : α
  children : α → List α
  positive : ∀ x, children x ≠ []

def Decl (T : Book α) (x : α) (s : List α) := s = T.children x

variable [DecidableEq α] {T : Book α} {s t : List α} {a b d : Nat} {v : α}

def number (u : List α) (i : α) : Int := u.count i
def row (T : Book α) (i x : α) := unitAt x i - number (T.children x) i
def columnEq (T : Book α) (v : α) (d : Nat) (w : α → Int) :=
  ∀ i, dot T.nodes (row T i) w = (d:Int) * unitAt v i

def Kills (T : Book α) (d : Nat) := ∀ v, ∃ w, columnEq T v d w
def Nonsingular (T : Book α) := ∃ d, 0 < d ∧ Kills T d

theorem number_one (x i : α) : number [x] i = unitAt x i := by
  by_cases h : x = i
  · subst i; simp [number,unitAt]
  simp [number,unitAt,h,Ne.symm h]

theorem number_add (u v : List α) (i : α) :
    number (u ++ v) i = number u i + number v i := by
  simp [number,List.count_append]

theorem number_repeat (u : List α) (n : Nat) (i : α) :
    number (copies u n) i = n * number u i := by
  induction n with
  | zero => simp [number,copies]
  | succ n ih =>
    rw [copies,number_add,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem zero_vanishes (T : Book α) : Kills T 0 := by
  intro x
  refine ⟨fun _ => 0,fun i => ?_⟩
  rw [dot_null _ (fun _ _ => rfl),Int.natCast_zero,Int.zero_mul]

theorem certificate (h : Eqw (Decl T) s t) :
    ∃ w, ∀ i, dot T.nodes (row T i) w = number s i - number t i := by
  induction h with
  | order e =>
    refine ⟨fun _ => 0,fun i => ?_⟩
    rw [dot_null _ (fun _ _ => rfl)]
    simp only [number,e.count_eq i,Int.sub_self]
  | @rule x y p =>
    refine ⟨unitAt x,fun i => ?_⟩
    rw [dot_unit T.nodup (T.all x),row,number_one,show y = T.children x from p]
  | back _ ih =>
    obtain ⟨w,b⟩ := ih
    exact ⟨fun i => (-1)*w i,fun i => by rw [dot_scale,b,Int.neg_one_mul]; omega⟩
  | chain _ _ i j =>
    obtain ⟨w,b⟩ := i
    obtain ⟨z,e⟩ := j
    exact ⟨fun x => w x + z x,fun x => by rw [dot_add,b,e]; omega⟩
  | extra _ _ i =>
    obtain ⟨w,b⟩ := i
    exact ⟨w,fun i => by rw [b,number_add,number_add]; omega⟩

theorem repeat_cert (h : Eqw (Decl T) (copies [v] a) (copies [v] (a+d))) :
    ∃ w, columnEq T v d w := by
  obtain ⟨w,b⟩ := certificate h.back
  refine ⟨w,fun i => ?_⟩
  rw [b,number_repeat,number_repeat,number_one,Int.natCast_add,Int.add_mul]
  omega

theorem necessary (h : SameMaps (Decl T) a (a+d)) : Kills T d :=
  fun v => repeat_cert (reduce_to_letters.mp h v)

theorem kills_multiple (p : Kills T d) (n : Nat) : Kills T (n*d) := by
  intro v
  obtain ⟨w,f⟩ := p v
  refine ⟨fun i => n*w i,fun i => ?_⟩
  rw [dot_scale,f,Int.natCast_mul,Int.mul_assoc]

theorem common_multiple (T : Book α) (s : List α)
    (h : ∀ v ∈ s, ∃ d, 0 < d ∧ ∃ w, columnEq T v d w) :
    ∃ n, 0 < n ∧ ∀ v ∈ s, ∃ w, columnEq T v n w := by
  induction s with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons v s ih =>
    obtain ⟨d,p,w,g⟩ := h v (by simp)
    obtain ⟨n,q,r⟩ := ih (fun z e => h z (by simp [e]))
    refine ⟨n*d,Nat.mul_pos q p,?_⟩
    intro x b
    rcases List.mem_cons.mp b with rfl|l
    · exact ⟨fun i => n*w i,fun i => by rw [dot_scale,g,Int.natCast_mul,Int.mul_assoc]⟩
    obtain ⟨z,f⟩ := r x l
    exact ⟨fun i => d*z i,fun i => by rw [dot_scale,f,Nat.mul_comm,Int.natCast_mul,Int.mul_assoc]⟩

theorem single_witness (h : ¬Nonsingular T) :
    ∃ v, ∀ a d : Nat, 0 < d → ¬Eqw (Decl T) (copies [v] a) (copies [v] (a+d)) := by
  apply Classical.byContradiction
  intro no
  have f (v) (_ : v ∈ T.nodes) : ∃ d, 0 < d ∧ ∃ w, columnEq T v d w := by
    apply Classical.byContradiction
    intro miss
    exact no ⟨v,fun a d g p => miss ⟨d,g,repeat_cert p⟩⟩
  obtain ⟨d,g,q⟩ := common_multiple T T.nodes f
  exact h ⟨d,g,fun v => q v (T.all v)⟩

end Observations.Tables
