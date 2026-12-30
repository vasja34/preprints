import SplitArithmetic.Runs

/-! The matching upper bound is one nonadaptive list, even when the
lower bound permits free determinant requests and arbitrary adaptivity. -/
namespace SplitArithmetic.Cost

def fixed (L : List Ask) : Program := fun w =>
  match L[w.length]? with
  | some q => .inr q
  | none => .inl (decide (1 ∉ w))

theorem fixed_run (m : ℤ) (T : Op) (L : List Ask) (K : List Ask) (v : List ℤ)
    (u : K.length = v.length) :
    ∃ b, Run m T (fixed (K++L)) v L b ∧
    (b=true ↔ 1 ∉ v ∧ ∀ q ∈ L, reply m T q ≠ 1) := by
  induction L generalizing K v with
  | nil =>
    refine ⟨decide (1 ∉ v),.output ?_,by simp⟩
    simp [fixed,← u]
  | cons x L ih =>
    obtain ⟨b,s,a⟩ := ih (K++[x]) (reply m T x :: v) (by simp [u])
    rw [List.append_assoc,List.singleton_append] at s
    refine ⟨b,.step ?_ s,?_⟩
    · unfold fixed
      rw [← u,List.getElem?_append_right (le_refl _),Nat.sub_self]
      rfl
    rw [a]
    rw [List.forall_mem_cons,List.mem_cons,not_or,eq_comm (a:=1)]
    tauto

def question (z : Key) := Ask.test z.2 (max 1 (z.1:ℤ)) (by omega)
noncomputable def questions (D : Data) (H : ℕ) := (pool D H).toList.map question

theorem price_questions (D : Data) (H : ℕ) : paid (questions D H) = (pool D H).card := by
  have h (l : List Key) : paid (l.map question) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.length_cons,← ih]
      simp [paid,question,price,add_comm]
  rw [questions,h,Finset.length_toList]

variable {D : Data} {H : ℕ} {T : Op}

theorem list_decides (t : promise D H T) :
    ∃ b, Run D.m T (fixed (questions D H)) [] (questions D H) b ∧
      (b = true ↔ reachAll T up) := by
  obtain ⟨b,r,w⟩ := fixed_run D.m T (questions D H) [] [] rfl
  refine ⟨b,r,?_⟩
  rw [w,prime_decision t,and_iff_right (by simp)]
  simp only [questions,List.forall_mem_map,Finset.mem_toList]
  apply forall_congr'
  rintro ⟨p,x⟩
  apply forall_congr'
  intro s
  have h := (listed.mp s).1.one_lt
  have y : max 1 (p:ℤ) = p := max_eq_right (by omega)
  simp [question,y,reply,declines]

theorem cost_upper (D : Data) (H : ℕ) :
    charged D H (fixed (questions D H)) (pool D H).card := by
  constructor
  · intro T u
    obtain ⟨b,v,d⟩ := list_decides u
    exact ⟨⟨_,_,v⟩,fun _ _ g => (unique g v).2.symm ▸ d⟩
  intro T u L b s
  obtain ⟨_,g,_⟩ := list_decides u
  rw [(unique s g).1,price_questions]

theorem optimum (D : Data) (h : 1 ≤ H) :
    IsLeast {B : ℕ | ∃ P, charged D H P B} (pool D H).card := by
  refine ⟨⟨_,cost_upper _ _⟩,?_⟩
  rintro B ⟨P,u,v⟩
  have k : promise D H (base D) := ⟨(starting D).1,by simpa [base,candidate] using h⟩
  obtain ⟨L,b,s⟩ := (u _ k).1
  exact (cost_lower u k (starting D).2 s).trans (v _ k L b s)

end SplitArithmetic.Cost
