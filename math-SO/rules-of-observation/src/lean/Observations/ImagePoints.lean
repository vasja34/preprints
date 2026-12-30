import Observations.Factors

/-! Produce the required finite list by writing longer runs before applying the code. -/
namespace Observations.Signed
open Term Form Run

def sizeOfRun : Run → Nat
  | tip => 1
  | more r => sizeOfRun r + 1

def rod : Nat → Run
  | 0 => tip
  | k + 1 => more (rod k)

theorem size_rod (k : Nat) : sizeOfRun (rod k) = k + 1 := by
  induction k <;> simp_all [rod,sizeOfRun]

theorem size_positive (r : Run) : 0 < sizeOfRun r := by
  cases r <;> simp [sizeOfRun]

theorem run_of_size (r : Run) : rod (sizeOfRun r - 1) = r := by
  induction r with
  | tip => rfl
  | more r ih =>
    have h : sizeOfRun r = sizeOfRun r - 1 + 1 := by have := size_positive r; omega
    rw [sizeOfRun, Nat.add_sub_cancel, h, rod, ih]

theorem run_unique {r s : Run} (h : sizeOfRun r = sizeOfRun s) : r = s :=
  (run_of_size r).symm.trans ((congrArg (fun i => rod (i-1)) h).trans (run_of_size s))

variable {n : Nat} {f : Term → Term} {d : Term}

theorem image_points (hd : ¬ d ≃ₛ c) (k : Nat) :
    ∃ L : List Term, L.length = k ∧ Distinct L ∧ ∀ z ∈ L, ∃ p, act d p = z := by
  let u (i : Nat) := showForm (pos (rod i))
  have aux (j : Nat) : ∃ L : List Term, L.length = j ∧ Distinct L ∧
      ∀ z ∈ L, ∃ i, i < j ∧ act d (u i) = z := by
    induction j with
    | zero => exact ⟨[],rfl,.nil,by simp⟩
    | succ j ih =>
      obtain ⟨L, size, sep, all⟩ := ih
      have fresh : ∀ z ∈ L, ¬ act d (u j) ≃ₛ z := by
        intro z hz h
        obtain ⟨i, hi, rfl⟩ := all z hz
        have e := (normal_iff _ _).mp ((faithful d hd _ _).mp h)
        simp only [u,normal_show,Form.pos.injEq] at e
        have eq := congrArg sizeOfRun e
        rw [size_rod,size_rod] at eq
        omega
      refine ⟨act d (u j) :: L, congrArg Nat.succ size, .cons fresh sep, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨j, Nat.lt_succ_self _, rfl⟩
      obtain ⟨i, hi, eq⟩ := all z hz
      exact ⟨i,Nat.lt_succ_of_lt hi,eq⟩
  obtain ⟨L, size, sep, all⟩ := aux k
  refine ⟨L,size,sep, fun z hz => ?_⟩
  obtain ⟨i,_,h⟩ := all z hz
  exact ⟨u i,h⟩

theorem zero_on_image (hd : ¬ d ≃ₛ c) (hf : DegreeAtMost n f)
    (vanish : ∀ t, f (act d t) ≃ₛ c) : ∀ z, f z ≃ₛ c := by
  obtain ⟨L, size, sep, all⟩ := image_points hd (n + 1)
  apply enough_roots hf sep (size.symm ▸ Nat.lt_succ_self n)
  intro z hz
  obtain ⟨p, rfl⟩ := all z hz
  exact vanish p

end Observations.Signed
