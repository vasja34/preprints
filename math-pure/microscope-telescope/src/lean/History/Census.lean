module

public import History.Observation

@[expose] public section

/-! Finite enumeration at one depth. The same list is reindexed by k and
by the setting, so tags remain distinct even for equal numeric values. -/
namespace History

def panels : List Panel := [.empty,.x,.y,.z,.xy,.xz,.yz,.xyz]

def atDepth (k : ℕ) : List Address :=
  panels.flatMap fun J => (List.range ((rows J).length + 2)).flatMap fun j =>
    (List.range (j+1)).map fun i => ⟨J,k,i,j⟩

theorem of_depth (k : ℕ) (a : Address) :
    a ∈ atDepth k ↔ a.k = k ∧ a.i ≤ a.j ∧ a.j ≤ (rows a.panel).length+1 := by
  have all (J : Panel) : J ∈ panels := by cases J <;> decide
  rcases a with ⟨J,l,i,j⟩
  simp only [atDepth, List.mem_flatMap, List.mem_range, List.mem_map, Address.mk.injEq]
  constructor
  · rintro ⟨p,_,v,hv,t,ht,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,by omega, by omega⟩
  · rintro ⟨rfl,hi,hj⟩
    exact ⟨J,all J,j,by omega,i,by omega,rfl,rfl,rfl,rfl⟩

theorem entries (k : ℕ) : (atDepth k).length = 102 := by
  simp [atDepth, panels, rows, List.range_succ]

theorem no_repeats (k : ℕ) : (atDepth k).Nodup := by
  have h : (atDepth 0).Nodup := by
    set_option maxRecDepth 20000 in
      set_option maxHeartbeats 4000000 in
        decide +kernel
  let move : Address → Address := fun a => ⟨a.panel,a.k+k,a.i,a.j⟩
  have inj : Function.Injective move := by
    intro a b
    cases a; cases b; simp [move]
  have same : atDepth k = (atDepth 0).map move := by
    simp [atDepth, move, List.map_flatMap, Function.comp_def]
  rw [same]
  exact h.map inj

def census (h : ℕ) := (List.range h).flatMap (fun k => atDepth (k+1))

theorem all_valid (h : ℕ) (a : Address) : a ∈ census h ↔ valid h a := by
  simp only [census, List.mem_flatMap, List.mem_range, of_depth, valid]
  constructor
  · rintro ⟨k,le,he,hi,hj⟩
    exact ⟨by omega,by omega,hi,hj⟩
  · rintro ⟨lo,hi,hij,hj⟩
    exact ⟨a.k-1,by omega,by omega,hij,hj⟩

theorem card (h : ℕ) : (census h).length = 102*h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold census at *
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [entries, Nat.mul_add]

theorem distinct (h : ℕ) : (census h).Nodup := by
  induction h with
  | zero => exact List.nodup_nil
  | succ h ih =>
    unfold census
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨ih,no_repeats _,?_⟩
    intro a ha b hb e
    subst b
    have lo := ((all_valid h a).mp ha).2.1
    have eq := ((of_depth _ a).mp hb).1
    omega

theorem paired_card (h : ℕ) : 2 * (census h).length = 204*h := by
  rw [card]
  omega

end History
