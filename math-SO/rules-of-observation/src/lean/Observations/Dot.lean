import Std

/-! Small finite linear algebra for the deterministic-table comparison.
All coordinates are indexed by explicit lists. -/
namespace Observations.Tables
variable {α : Type} {s u : List α} {v w : α → Int}

def total (s : List α) (f : α → Int) := (s.map f).sum

theorem total_nil (f : α → Int) : total [] f = 0 := rfl

theorem total_cons (a : α) (s : List α) (f : α → Int) :
    total (a::s) f = f a + total s f := by simp [total]

theorem total_congr (h : ∀ a ∈ s, v a = w a) : total s v = total s w := by
  unfold total
  rw [List.map_congr_left h]

theorem total_zero (h : ∀ a ∈ s, v a = 0) : total s v = 0 := by
  induction s with
  | nil => rfl
  | cons a s i =>
    rw [total_cons,h a (by simp),i (fun z g => h z (by simp [g])),Int.add_zero]

theorem total_add (s : List α) (v w : α → Int) :
    total s (fun i => v i + w i) = total s v + total s w := by
  induction s with
  | nil => rfl
  | cons a s i => rw [total_cons,total_cons,total_cons,i]; omega

theorem total_sub (s : List α) (v w : α → Int) :
    total s (fun i => v i - w i) = total s v - total s w := by
  induction s with
  | nil => rfl
  | cons a s i => rw [total_cons,total_cons,total_cons,i]; omega

theorem total_scale (s : List α) (v : α → Int) (n : Int) :
    total s (fun i => n * v i) = n * total s v := by
  induction s with
  | nil => simp [total]
  | cons a s i => rw [total_cons,total_cons,i,Int.mul_add]

theorem total_perm (h : s.Perm u) (f : α → Int) : total s f = total u f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem total_filter (f : α → Bool) (h : ∀ a ∈ s, f a = false → v a = 0) :
    total (s.filter f) v = total s v := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have e := ih (fun z g => h z (by simp [g]))
    cases b : f a with
    | true => simp [b,total_cons,e]
    | false => simp [b,total_cons,e,h a (by simp) b]

theorem total_flip {γ : Type} (s : List α) (u : List γ) (f : α → γ → Int) :
    total s (fun i => total u (f i)) = total u (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil => exact (total_zero (fun _ _ => rfl : ∀ _ ∈ u, total ([] : List α) (fun _ => 0) = 0)).symm
  | cons a s ih =>
    rw [total_cons,ih]
    simp only [total_cons,total_add]

def dot (s : List α) (v w : α → Int) := total s (fun i => v i * w i)

theorem dot_comm (s : List α) (v w : α → Int) : dot s v w = dot s w v :=
  total_congr (fun _ _ => Int.mul_comm _ _)

theorem dot_null (v : α → Int) (h : ∀ a ∈ s, w a = 0) : dot s v w = 0 :=
  total_zero fun i a => by rw [h i a,Int.mul_zero]

theorem dot_add (s : List α) (r v w : α → Int) :
    dot s r (fun i => v i + w i) = dot s r v + dot s r w := by
  simp only [dot,Int.mul_add,total_add]

theorem dot_sub (s : List α) (r v w : α → Int) :
    dot s r (fun i => v i - w i) = dot s r v - dot s r w := by
  simp only [dot,Int.mul_sub,total_sub]

theorem dot_scale (s : List α) (r v : α → Int) (n : Int) :
    dot s r (fun i => n * v i) = n * dot s r v := by
  unfold dot
  rw [← total_scale]
  exact total_congr fun _ _ => Int.mul_left_comm _ _ _

variable [DecidableEq α]

def unitAt (a i : α) : Int := if i = a then 1 else 0

theorem dot_unit (d : s.Nodup) {a : α} (h : a ∈ s) (w : α → Int) :
    dot s w (unitAt a) = w a := by
  unfold dot
  rw [total_perm (List.perm_cons_erase h),total_cons]
  have e : total (s.erase a) (fun i => w i * unitAt a i) = 0 := by
    apply total_zero
    intro i hi
    have : i ≠ a := by rintro rfl; exact d.not_mem_erase hi
    simp [unitAt,this]
  rw [e]; simp [unitAt]

theorem dot_erase {a : α} (h : a ∈ s) (v : α → Int) (e : w a = 0) :
    dot (s.erase a) v w = dot s v w := by
  unfold dot
  rw [total_perm (List.perm_cons_erase h),total_cons,e,Int.mul_zero,Int.zero_add]

end Observations.Tables
