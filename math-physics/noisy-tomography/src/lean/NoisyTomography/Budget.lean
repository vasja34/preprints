import NoisyTomography.Marked

/-! Worst-case depth on a supplied scale band. The query may use any prime and any arrow. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

open SymplecticTomography.Shtuka

def depth (f ε : ℝ) : ℕ → Set (Datum OneMode) → Prop
  | 0, S => ∃ g : ℝ, ∀ z ∈ S, Covers f g (firstValue z)
  | n+1, S => ∃ q : Question OneMode, ∀ b : ℝ,
      depth f ε n {z ∈ S | |b - cutRead z q| ≤ ε}

def spanRatio (f r : ℝ) (n : ℕ) := r^2 * pitch f r ^ (2^n : ℕ)

variable {r f x a ε : ℝ} {S : Set (Datum OneMode)} {m n : ℕ}

theorem depth_upper (p : Nat.Primes) (hr : 1 < r) (hf : r < f) (hx : 0 < x)
    (h : 2*ε < shift r x) (ha : 0 < a)
    (band : ∀ z ∈ S, z ∈ inputs omegaObject OneMode ∧ firstValue z ∈ Icc a (spanRatio f r n*a)) :
    depth f ε n S := by
  have pr : 0 < r := by linarith
  have pf : 0 < f := by linarith
  have pq := lt_trans zero_lt_one (pitch_gt hr hf)
  induction n generalizing S a with
  | zero =>
    rw [depth]
    refine ⟨f*a,fun z hz => ?_⟩
    obtain ⟨_,lo,hi⟩ := band z hz
    refine ⟨hi.trans_eq ?_,mul_le_mul_of_nonneg_left lo pf.le⟩
    rw [spanRatio,pow_zero,pow_one,pitch]
    field_simp
  | succ n ih =>
    let mid := pitch f r ^ (2^n : ℕ) * a
    have pm : 0 < mid := by unfold mid; positivity
    rw [depth]
    refine ⟨(p,scaleAt r x mid • firstAxis),fun b => ?_⟩
    have dec (z) (hz : z ∈ S) (ok : |b-cutRead z (p,scaleAt r x mid • firstAxis)| ≤ ε) :
        (high ε r x b → mid < firstValue z) ∧ (¬high ε r x b → firstValue z < r^2*mid) := by
      have u := (band z hz).1
      rw [read_scaled u p _ pm] at ok
      exact two_decisions hr hx h pm (pair_pos (actual_model u).1 (axis_ne _)) ok
    by_cases q : high ε r x b
    · refine ih pm (fun z hz => ⟨(band z hz.1).1,((dec z hz.1 hz.2).1 q).le,?_⟩)
      refine (band z hz.1).2.2.trans_eq ?_
      unfold spanRatio mid
      rw [pow_succ (2:ℕ) n, pow_mul, sq]
      ring
    · refine ih ha (fun z hz => ⟨(band z hz.1).1,(band z hz.1).2.1,?_⟩)
      exact ((dec z hz.1 hz.2).2 q).le.trans_eq (by unfold spanRatio mid; ring)

theorem answer_menu (ε : ℝ) (m : ℕ) (hm : 0 < m) :
    ∃ F : Finset ℝ, F.card ≤ m ∧ ∀ a ∈ Icc (0:ℝ) (2*m*ε), ∃ b ∈ F, |b-a| ≤ ε := by
  classical
  cases m with
  | zero =>
    omega
  | succ n =>
    clear hm
    induction n with
    | zero =>
      refine ⟨{ε},by simp,fun a h => ⟨ε,by simp,?_⟩⟩
      norm_num [mem_Icc] at h
      rw [abs_le]
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨F,c,u⟩ := ih
      let b := 2*(n+1:ℕ)*ε+ε
      refine ⟨insert b F,le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ c),fun a h => ?_⟩
      by_cases ha : a ≤ 2*(n+1:ℕ)*ε
      · obtain ⟨t,ht,w⟩ := u a ⟨h.1,ha⟩
        exact ⟨t,Finset.mem_insert_of_mem ht,w⟩
      refine ⟨b,Finset.mem_insert_self _ _,?_⟩
      unfold b
      rw [abs_le]
      simp only [mem_Icc,Nat.cast_succ] at h ha ⊢
      constructor <;> linarith


theorem depth_cover (hm : 1/2 ≤ 2*(m:ℝ)*ε) (sub : S ⊆ inputs omegaObject OneMode)
    (h : depth f ε n S) :
    ∃ F : Finset ℝ, F.card ≤ m^n ∧ ∀ z ∈ S, ∃ g ∈ F, Covers f g (firstValue z) := by
  classical
  have hp : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e] at hm; norm_num at hm
  obtain ⟨D,c,menu⟩ := answer_menu ε m hp
  induction n generalizing S with
  | zero =>
    rw [depth] at h
    obtain ⟨g,hg⟩ := h
    exact ⟨{g},by simp,fun z hz => ⟨_,Finset.mem_singleton_self g,hg z hz⟩⟩
  | succ n ih =>
    rw [depth] at h
    obtain ⟨q,k⟩ := h
    have g (b) := ih (S := {z ∈ S | |b - cutRead z q| ≤ ε}) (fun _ hz => sub hz.1) (k b)
    choose F num cover using g
    refine ⟨D.biUnion F,?_,fun z hz => ?_⟩
    · calc
        _ ≤ ∑ i ∈ D, (F i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ D, m^n := Finset.sum_le_sum fun i _ => num i
        _ = D.card * m^n := by simp
        _ ≤ m^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ c
    · have u : cutRead z q ∈ Icc (0:ℝ) (2*m*ε) := by
        rw [read_cut (sub hz)]
        by_cases pos : 0 < energy q.2 (target omegaObject z)
        · exact ⟨(tail_open pos).1.le,(tail_open pos).2.le.trans hm⟩
        · rw [tailRank,ite_eq_right pos]
          exact ⟨le_rfl,by linarith⟩
      obtain ⟨i,hi,ok⟩ := menu _ u
      obtain ⟨b,hb,t⟩ := cover i z ⟨hz,ok⟩
      exact ⟨b,Finset.mem_biUnion.mpr ⟨i,hi,hb⟩,t⟩

theorem depth_lower (hf : 1 < f) (hm : 1/2 ≤ 2*(m:ℝ)*ε)
    (sub : S ⊆ inputs omegaObject OneMode) (h : depth f ε n S)
    {k : ℕ} (s : Fin k → ℝ) (reach : ∀ i, ∃ z ∈ S, firstValue z = s i)
    (sep : ∀ i j, i < j → f^2*s i < s j) : k ≤ m^n := by
  obtain ⟨F,c,cover⟩ := depth_cover hm sub h
  have w (i : Fin k) : ∃ g : F, Covers f g (s i) := by
    obtain ⟨z,hz,eq⟩ := reach i
    obtain ⟨g,hg,u⟩ := cover z hz
    exact ⟨⟨g,hg⟩,by rwa [← eq]⟩
  choose g ok using w
  have inj : Function.Injective g := by
    intro i j e
    have v := ok i
    rw [e] at v
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (incompatible hf (sep i j lt) v (ok j)).elim
    · exact eq
    · exact (incompatible hf (sep j i gt) (ok j) v).elim
  have p := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_coe] at p
  exact p.trans c

theorem unbounded_depth (hf : 1 < f) (he : 0 < ε) (n : ℕ) :
    ¬ depth f ε n (inputs omegaObject OneMode) := by
  intro h
  obtain ⟨m,hm⟩ := exists_nat_gt ((1/2)/(2*ε))
  have p : 1/2 ≤ 2*(m:ℝ)*ε := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2*ε)).mp hm]
  obtain ⟨F,_,v⟩ := depth_cover p (Set.Subset.refl _) h
  obtain ⟨K,u⟩ := (F.finite_toSet.bddAbove)
  obtain ⟨z,hz,eq,_⟩ := actual_squeeze (show 0 < max 0 (f*K)+1 by
    linarith [le_max_left (0:ℝ) (f*K)])
  obtain ⟨g,hg,a,_⟩ := v z hz
  rw [eq] at a
  linarith only [a,mul_le_mul_of_nonneg_left (u hg) (by linarith : 0 ≤ f),le_max_right (0:ℝ) (f*K)]

end NoisyTomography
