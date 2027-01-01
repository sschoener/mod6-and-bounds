import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
open Finset
namespace CC2.Product
variable {ι K : Type} [Field K]

/-- G is a linear combination of at most a atoms U ↦ ∏_{j ∈ U} θ j with all factors in R. -/
def Sparse (R : Finset K) (a : ℕ) (G : Finset ι → K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (θ : I → ι → K) (c : I → K),
    Fintype.card I ≤ a ∧ (∀ i j, θ i j ∈ R) ∧ ∀ U, G U = ∑ i, c i * ∏ j ∈ U, θ i j
variable {R : Finset K} {a b : ℕ} {G H : Finset ι → K}

/-- A function with a nonzero value has at least one atom. -/
theorem Sparse.pos (h : Sparse R a G) {U : Finset ι} (hU : G U ≠ 0) : 1 ≤ a := by
  obtain ⟨I,_,θ,c,hc,_,hG⟩ := h
  by_contra hn
  have h0 : Fintype.card I = 0 := by omega
  haveI := Fintype.card_eq_zero_iff.mp h0
  exact hU (by rw [hG,Finset.univ_eq_empty,Finset.sum_empty])

/-- Products multiply the numbers of atoms. -/
theorem Sparse.mul (hmul : ∀ x ∈ R, ∀ y ∈ R, x*y ∈ R) (hG : Sparse R a G) (hH : Sparse R b H) :
    Sparse R (a*b) (fun U => G U * H U) := by
  obtain ⟨I,_,θ,c,hc,hθ,hG⟩ := hG
  obtain ⟨J,_,η,e,he,hη,hH⟩ := hH
  refine ⟨I × J,inferInstance,fun ij k => θ ij.1 k * η ij.2 k,fun ij => c ij.1 * e ij.2,?_,
    fun ij k => hmul _ (hθ _ _) _ (hη _ _),fun U => ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hc he
  · beta_reduce
    rw [hG,hH,Finset.sum_mul_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_mul_distrib]; ring
variable [DecidableEq ι]

/-- Fixing the inputs of B to one keeps the number of atoms. -/
theorem Sparse.shift (h1 : (1:K) ∈ R) (hG : Sparse R a G) (B : Finset ι) :
    Sparse R a (fun U => G (B ∪ U)) := by
  obtain ⟨I,_,θ,c,hc,hθ,hG⟩ := hG
  refine ⟨I,inferInstance,fun i j => if j ∈ B then 1 else θ i j,fun i => c i * ∏ j ∈ B, θ i j,hc,
    fun i j => ?_,fun U => ?_⟩
  · beta_reduce
    split_ifs
    · exact h1
    · exact hθ i j
  · beta_reduce
    rw [hG]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∏ j ∈ B ∪ U, θ i j = (∏ j ∈ B, θ i j) * ∏ j ∈ U \ B, θ i j := by
      rw [← Finset.union_sdiff_self_eq_union,Finset.prod_union Finset.disjoint_sdiff]
    have e2 : ∏ j ∈ U, (if j ∈ B then 1 else θ i j) = ∏ j ∈ U \ B, θ i j := by
      rw [← Finset.prod_subset (Finset.sdiff_subset : U \ B ⊆ U)]
      · refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.mem_sdiff.mp hj).2]
      · intro j hj hn
        rw [if_pos]
        by_contra hb
        exact hn (Finset.mem_sdiff.mpr ⟨hj,hb⟩)
    rw [e1,e2,mul_assoc]

/-- **Covering.** A combination of atoms that is nonzero at ∅ and vanishes at every nonempty
subset of X has at least (q/(q−1))^|X| atoms, q = |R|. -/
theorem covering (h0 : (0:K) ∉ R) {I : Type} [Fintype I] (θ : I → ι → K) (c : I → K)
    (hθ : ∀ i j, θ i j ∈ R) (hG : ∀ U, G U = ∑ i, c i * ∏ j ∈ U, θ i j) (X : Finset ι)
    (hne : G ∅ ≠ 0) (hX : ∀ B ⊆ X, B.Nonempty → G B = 0) :
    R.card ^ X.card ≤ Fintype.card I * (R.card - 1) ^ X.card := by
  classical
  have key : ∀ r : ι → K, (∀ j ∈ X, r j ∈ R) → ∃ i, ∀ j ∈ X, θ i j ≠ r j := by
    intro r hr
    have e1 : ∑ U ∈ X.powerset, G U * ∏ j ∈ X \ U, (-r j) = G ∅ * ∏ j ∈ X, (-r j) := by
      rw [Finset.sum_eq_single ∅]
      · rw [Finset.sdiff_empty]
      · intro U hU hUne
        rw [hX U (Finset.mem_powerset.mp hU) (Finset.nonempty_iff_ne_empty.mpr hUne),zero_mul]
      · intro h; exact absurd (Finset.empty_mem_powerset X) h
    have e2 : ∑ U ∈ X.powerset, G U * ∏ j ∈ X \ U, (-r j) =
        ∑ i, c i * ∏ j ∈ X, (θ i j + -r j) := by
      simp_rw [hG,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_add,Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      ring
    have hnz : G ∅ * ∏ j ∈ X, (-r j) ≠ 0 := by
      refine mul_ne_zero hne (Finset.prod_ne_zero_iff.mpr fun j hj => neg_ne_zero.mpr ?_)
      intro h; exact h0 (h ▸ hr j hj)
    rw [← e1,e2] at hnz
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    refine ⟨i,fun j hj he => hi ?_⟩
    rw [Finset.prod_eq_zero hj (by rw [he,add_neg_cancel]),mul_zero]
  have cover : X.pi (fun _ => R) ⊆
      Finset.univ.biUnion (fun i => X.pi (fun j => R.erase (θ i j))) := by
    intro f hf
    rw [Finset.mem_pi] at hf
    obtain ⟨i,hi⟩ := key (fun j => if h : j ∈ X then f j h else 1)
      (fun j hj => by beta_reduce; rw [dif_pos hj]; exact hf j hj)
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_pi.mpr fun j hj =>
      Finset.mem_erase.mpr ⟨?_,hf j hj⟩⟩
    have h := hi j hj
    beta_reduce at h
    rw [dif_pos hj] at h
    exact Ne.symm h
  have hcard := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  rw [Finset.card_pi,Finset.prod_const] at hcard
  have each : ∀ i ∈ (Finset.univ : Finset I),
      (X.pi (fun j => R.erase (θ i j))).card ≤ (R.card - 1) ^ X.card := by
    intro i _
    rw [Finset.card_pi]
    simp_rw [Finset.card_erase_of_mem (hθ i _)]
    rw [Finset.prod_const]
  calc R.card ^ X.card ≤ ∑ i : I, (X.pi (fun j => R.erase (θ i j))).card := hcard
    _ ≤ ∑ _i : I, (R.card - 1) ^ X.card := Finset.sum_le_sum each
    _ = Fintype.card I * (R.card - 1) ^ X.card := by
        rw [Finset.sum_const,Finset.card_univ]; rfl

/-- The arithmetic of one round. -/
private theorem step {q m a e e' l P : ℕ} (hP : 1 ≤ P) (key : q^e' ≤ m^e' * (a*a)^(P-1))
    (hprev : q^(l-1) ≤ a * m^(l-1)) (he : e = e' + (l-1)) : q^e ≤ m^e * a^(2*P-1) := by
  have h2 : 2*P - 1 = 2*(P-1) + 1 := by omega
  rw [he,pow_add,pow_add,h2]
  calc q^e' * q^(l-1) ≤ (m^e' * (a*a)^(P-1)) * (a * m^(l-1)) := Nat.mul_le_mul key hprev
    _ = m^e' * m^(l-1) * a^(2*(P-1)+1) := by ring

/-- **Product over merged cubes.** Let R be a finite set of nonzero elements of a field that
contains 1 and is closed under multiplication, q = |R|. Let G be a combination of at most a atoms
with factors in R that is nonzero at ∅. Suppose that for all D+1 pairwise disjoint nonempty blocks
inside Y the function G vanishes at the union of a nonempty subfamily of the blocks. Then
q^(|Y|−D) ≤ (q−1)^(|Y|−D)·a^(2^(D+1)−1). -/
theorem bound (h1 : (1:K) ∈ R) (h0 : (0:K) ∉ R) (hmul : ∀ x ∈ R, ∀ y ∈ R, x*y ∈ R) :
    ∀ (D a : ℕ) (G : Finset ι → K) (Y : Finset ι), Sparse R a G → G ∅ ≠ 0 →
      (∀ C : Fin (D+1) → Finset ι, (∀ j, C j ⊆ Y) → (∀ j, (C j).Nonempty) →
        (∀ j k, j ≠ k → Disjoint (C j) (C k)) →
        ∃ J : Finset (Fin (D+1)), J.Nonempty ∧ G (J.biUnion C) = 0) →
      R.card ^ (Y.card - D) ≤ (R.card - 1) ^ (Y.card - D) * a ^ (2^(D+1) - 1) := by
  intro D
  induction D with
  | zero =>
    intro a G Y hG hne hcube
    obtain ⟨I,_,θ,c,hc,hθ,hGe⟩ := hG
    have hX : ∀ B ⊆ Y, B.Nonempty → G B = 0 := by
      intro B hB hBn
      obtain ⟨J,hJ,hz⟩ := hcube (fun _ => B) (fun _ => hB) (fun _ => hBn)
        (fun j k hjk => absurd (Fin.ext (by omega)) hjk)
      have hu : J.biUnion (fun _ => B) = B := by
        obtain ⟨j,hj⟩ := hJ
        ext x
        simp only [Finset.mem_biUnion]
        exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨j,hj,h⟩⟩
      rwa [hu] at hz
    have hcov := covering h0 θ c hθ hGe Y hne hX
    have e2 : 2^(0+1) - 1 = 1 := by norm_num
    rw [e2,pow_one,Nat.sub_zero]
    calc R.card ^ Y.card ≤ Fintype.card I * (R.card - 1) ^ Y.card := hcov
      _ ≤ a * (R.card - 1) ^ Y.card := Nat.mul_le_mul_right _ hc
      _ = (R.card - 1) ^ Y.card * a := Nat.mul_comm _ _
  | succ D ih =>
    intro a G Y hG hne hcube
    have ha : 1 ≤ a := hG.pos hne
    have hP : 1 ≤ 2^(D+1) := Nat.one_le_two_pow
    have e2 : 2^(D+1+1) = 2 * 2^(D+1) := by ring
    rw [e2]
    by_cases hex : ∃ l, l ≤ Y.card - (D+1) ∧ a * (R.card - 1)^l < R.card^l
    · obtain ⟨hle,hl⟩ := Nat.find_spec hex
      have hl1 : 1 ≤ Nat.find hex := by
        by_contra hn
        have h0' : Nat.find hex = 0 := by omega
        rw [h0'] at hl
        simp at hl
        omega
      have hprev : R.card^(Nat.find hex - 1) ≤ a * (R.card - 1)^(Nat.find hex - 1) := by
        have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
        push_neg at hmin
        exact hmin (by omega)
      generalize Nat.find hex = l at hle hl hl1 hprev
      obtain ⟨X,hXY,hXc⟩ := Finset.exists_subset_card_eq (show l ≤ Y.card by omega)
      obtain ⟨I,_,θ,c,hc,hθ,hGe⟩ := id hG
      have hB : ∃ B ⊆ X, B.Nonempty ∧ G B ≠ 0 := by
        by_contra hn
        push_neg at hn
        have hcov := covering h0 θ c hθ hGe X hne hn
        rw [hXc] at hcov
        have : R.card^l ≤ a * (R.card - 1)^l := hcov.trans (Nat.mul_le_mul_right _ hc)
        omega
      obtain ⟨B,hBX,hBn,hBne⟩ := hB
      have hG' : Sparse R (a*a) (fun U => G U * G (B ∪ U)) := hG.mul hmul (hG.shift h1 B)
      have hne' : G ∅ * G (B ∪ ∅) ≠ 0 := by
        rw [Finset.union_empty]; exact mul_ne_zero hne hBne
      have hcube' : ∀ C : Fin (D+1) → Finset ι, (∀ j, C j ⊆ Y \ X) → (∀ j, (C j).Nonempty) →
          (∀ j k, j ≠ k → Disjoint (C j) (C k)) →
          ∃ J : Finset (Fin (D+1)), J.Nonempty ∧ G (J.biUnion C) * G (B ∪ J.biUnion C) = 0 := by
        intro C hCY hCn hCd
        have hBC : ∀ j, Disjoint B (C j) := fun j =>
          Finset.disjoint_of_subset_left hBX
            (Finset.disjoint_of_subset_right (hCY j) Finset.disjoint_sdiff)
        obtain ⟨J,hJ,hz⟩ := hcube (Fin.cons B C)
          (fun j => by
            cases j using Fin.cases with
            | zero => simpa using hBX.trans hXY
            | succ k => simpa using (hCY k).trans Finset.sdiff_subset)
          (fun j => by
            cases j using Fin.cases with
            | zero => simpa using hBn
            | succ k => simpa using hCn k)
          (fun j k hjk => by
            cases j using Fin.cases with
            | zero =>
              cases k using Fin.cases with
              | zero => exact absurd rfl hjk
              | succ k => simpa using hBC k
            | succ j =>
              cases k using Fin.cases with
              | zero => simpa using (hBC j).symm
              | succ k => simpa using hCd j k (fun h => hjk (by rw [h])))
        have hunion : J.biUnion (Fin.cons B C : Fin (D+1+1) → Finset ι) =
            (if (0 : Fin (D+1+1)) ∈ J then B else ∅) ∪
              (Finset.univ.filter fun j : Fin (D+1) => j.succ ∈ J).biUnion C := by
          ext x
          simp only [Finset.mem_biUnion,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨j,hj,hx⟩
            cases j using Fin.cases with
            | zero => left; rw [if_pos hj]; simpa using hx
            | succ k => right; exact ⟨k,hj,by simpa using hx⟩
          · rintro (hx | ⟨k,hk,hx⟩)
            · by_cases h0J : (0 : Fin (D+1+1)) ∈ J
              · rw [if_pos h0J] at hx
                exact ⟨0,h0J,by simpa using hx⟩
              · rw [if_neg h0J] at hx
                exact absurd hx (Finset.not_mem_empty x)
            · exact ⟨k.succ,hk,by simpa using hx⟩
        rw [hunion] at hz
        by_cases h0J : (0 : Fin (D+1+1)) ∈ J
        · rw [if_pos h0J] at hz
          refine ⟨Finset.univ.filter fun j : Fin (D+1) => j.succ ∈ J,?_,by rw [hz,mul_zero]⟩
          by_contra hn
          rw [Finset.not_nonempty_iff_eq_empty] at hn
          rw [hn,Finset.biUnion_empty,Finset.union_empty] at hz
          exact hBne hz
        · rw [if_neg h0J,Finset.empty_union] at hz
          refine ⟨Finset.univ.filter fun j : Fin (D+1) => j.succ ∈ J,?_,by rw [hz,zero_mul]⟩
          obtain ⟨j,hj⟩ := hJ
          cases j using Fin.cases with
          | zero => exact absurd hj h0J
          | succ k => exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      have key := ih (a*a) _ (Y \ X) hG' hne' hcube'
      have hcardY : (Y \ X).card = Y.card - l := by rw [Finset.card_sdiff hXY,hXc]
      rw [hcardY] at key
      exact step hP key hprev (by omega)
    · push_neg at hex
      have h := hex (Y.card - (D+1)) le_rfl
      calc R.card ^ (Y.card - (D+1)) ≤ a * (R.card - 1) ^ (Y.card - (D+1)) := h
        _ = (R.card - 1) ^ (Y.card - (D+1)) * a := Nat.mul_comm _ _
        _ ≤ (R.card - 1) ^ (Y.card - (D+1)) * a ^ (2 * 2^(D+1) - 1) :=
            Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) a)
end CC2.Product
