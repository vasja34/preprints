module

public import SmithLayers.Windows

@[expose] public section

noncomputable section
namespace SmithLayers.Equal

open Finset SmithLayers.Integral SmithLayers.Tensor
variable {a b c d e n j k m : ℕ} {T : Mask}

def cone (n : ℕ) (T : Mask) : Vector n :=
  fun w => if T ⊆ marks w then 1 else 0

def strip (n : ℕ) (T : Mask) (i : ℕ) : Vector n :=
  fun w => if T ⊆ marks w then ((marks w).card-T.card).choose i else (0:ℤ)

theorem extend_strip (n : ℕ) (T : Mask) (i : ℕ) :
    strip n T i =
      ∑ Y ∈ layer n (T.card+i), if T ⊆ Y then cone n Y else 0 := by
  funext w
  unfold Vector at *
  simp only [Finset.sum_apply]
  simp only [ite_apply,cone,Pi.zero_apply]
  have e := count_extensions (d:=T.card+i) (marks w) (Nat.le_add_right T.card i)
    (marks_sub w) (1:ℤ)
  rw [Nat.add_sub_cancel_left] at e
  rw [e]
  simp [strip,mul_ite]

theorem delta_cone (p : T ⊆ range n) (b : 2*T.card ≤ n) :
    ∃ u : Mask → ℤ, ∀ R : Mask, R ⊆ range n →
    (if T ⊆ R then (1:ℤ) else 0) =
      ∑ S ∈ tags n T.card,
        if S ⊆ R then ((R.card-S.card).choose (T.card-S.card) : ℤ) * u S else 0 := by
  obtain ⟨u,h⟩ := test_delta b T
  refine ⟨u,fun R r => ?_⟩
  have v : (if T ⊆ R then (1:ℤ) else 0) =
      ∑ Y ∈ layer n T.card, if Y ⊆ R then testSum n T.card u Y else 0 := by
    rw [sum_eq_single_of_mem T (mem_powersetCard.mpr ⟨p,rfl⟩)]
    · rw [h T (mem_powersetCard.mpr ⟨p,rfl⟩),ite_eq_left rfl]
    intro Y y ne
    simp [h Y y,ne]
  rw [v]
  simp only [testSum,Finset.ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun S s => ?_
  have g := count_extensions R (is_tag.mp s).2.2 r (u S)
  rw [sum_congr (s₂:=layer n T.card) rfl (g:=fun Y => if S ⊆ Y then (if Y ⊆ R then u S else 0) else 0)
    (by intro Y _;split_ifs <;> rfl),g]
  simp [mul_ite]

theorem cone_mem (p : T ⊆ range n) (h : T.card ≤ c) (a' : c ≤ a) (b' : c ≤ b) :
    cone n T ∈ bands n a b c := by
  by_cases q : ∃ R, middle n a b R
  · obtain ⟨R,_,r,s⟩ := q
    obtain ⟨u,g⟩ := delta_cone p (by omega)
    let x : Family := fun S i => if S ∈ tags n T.card ∧ i = T.card-S.card then u S else 0
    refine ⟨x, fun Q e => ?_⟩
    let v : Mask → ℤ := fun S => ((Q.card-S.card).choose (T.card-S.card) : ℤ) * u S
    have z : evaluated c Q.card x = fun S => if S ∈ tags n T.card then v S else 0 := by
      funext S
      by_cases f : S ∈ tags n T.card
      · have k : T.card-S.card < c-S.card+1 := by omega
        simp [evaluated,value,x,f,mul_ite,sum_ite_eq',k,v]
      · simp [evaluated,value,x,f]
    unfold cone synth
    rw [read_bits e.1,z,test_wide h]
    exact g Q e.1
  exact ⟨0,fun R h => False.elim (q ⟨R,h⟩)⟩

def build (n c : ℕ) (x : Family) : Vector n :=
  ∑ T ∈ tags n c, ∑ i ∈ range (c-T.card+1), x T i • strip n T i

theorem build_apply (n c : ℕ) (x : Family) (w : Word (Sites n)) :
    build n c x w = synth n c x (marks w) := by
  unfold build synth testSum evaluated value Vector
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,strip]
  refine sum_congr rfl fun T _ => ?_
  split <;> simp_all [mul_comm]

theorem build_mem {H : AddSubgroup (Vector n)} (x : Family)
    (p : ∀ T : Mask, T ⊆ range n → T.card ≤ c → cone n T ∈ H) : build n c x ∈ H := by
  refine H.sum_mem fun T h => H.sum_mem fun i hi => H.zsmul_mem ?_ _
  rw [extend_strip]
  refine H.sum_mem fun Y y => ?_
  split
  · obtain ⟨s,v⟩ := mem_powersetCard.mp y
    have := (is_tag.mp h).2.2
    have := mem_range.mp hi
    exact p Y s (by omega)
  exact H.zero_mem

end SmithLayers.Equal
