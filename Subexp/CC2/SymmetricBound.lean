import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Circuit
import CC2.Degree
import CC2.Goal
import CC2.Model
import CC2.Subexp
import CC2.Symmetry
open Finset
open scoped Classical
noncomputable section
namespace CC2.SymmetricBound
variable {n s : ℕ}

theorem sum_fixed {α : Type} [Fintype α] [DecidableEq α] {p r : ℕ} [Fact p.Prime]
    (τ : α → α) (hτ : τ^[p ^ r] = id) (f : α → ZMod p) (hf : ∀ a, f (τ a) = f a) :
    ∑ a, f a = ∑ a ∈ univ.filter (fun a => τ a = a), f a := by
  rw [← Finset.sum_fiberwise univ f (fun a => f a),
    ← Finset.sum_fiberwise (univ.filter (fun a => τ a = a)) f (fun a => f a)]
  apply sum_congr rfl
  intro c _
  rw [sum_congr rfl (fun a ha => (mem_filter.mp ha).2), sum_const,
    sum_congr rfl (fun a ha => (mem_filter.mp ha).2), sum_const, nsmul_eq_mul, nsmul_eq_mul]
  congr 1
  -- the level set {f = c} is τ-invariant
  let A := {a : α // f a = c}
  let g : Function.End A := fun a => ⟨τ a.1, (hf a.1).trans a.2⟩
  have hg : ∀ m (a : A), ((g ^ m) a).1 = τ^[m] a.1 := by
    intro m
    induction m with
    | zero => intro a; rfl
    | succ m ih =>
      intro a
      rw [pow_succ, Function.iterate_succ_apply]
      change ((g ^ m) (g a)).1 = _
      rw [ih]
  have hpow : g ^ p ^ r = 1 := by
    funext a
    apply Subtype.ext
    rw [hg, hτ]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := A) (f := g) hpow
  have e1 : Fintype.card A = (univ.filter (fun a => f a = c)).card := by
    rw [Fintype.card_subtype]
  have e2 : Fintype.card g.fixedPoints =
      ((univ.filter (fun a => τ a = a)).filter (fun a => f a = c)).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine ⟨fun a => ⟨a.1.1, by
        have h := a.2
        simp only [Function.mem_fixedPoints, Function.IsFixedPt] at h
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨congrArg Subtype.val h, a.1.2⟩⟩,
      fun a => ⟨⟨a.1, (mem_filter.mp a.2).2⟩, by
        simp only [Function.mem_fixedPoints, Function.IsFixedPt]
        apply Subtype.ext
        exact (mem_filter.mp (mem_filter.mp a.2).1).2⟩, fun a => rfl, fun a => rfl⟩
  rw [e1, e2] at hmod
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

instance : Fintype (Gate n) :=
  Fintype.ofEquiv ((Fin n → Bit) × (Fin n → Trit) × (Bit → Trit → ZMod 6))
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun g => (g.a, g.b, g.table), fun _ => rfl, fun _ => rfl⟩

def perm (σ : Equiv.Perm (Fin n)) (g : Gate n) : Gate n := ⟨g.a ∘ σ, g.b ∘ σ, g.table⟩

/-- Every permutation of the inputs permutes the gates. -/
def Symmetric (C : Fin s → Gate n) :=
  ∀ σ : Equiv.Perm (Fin n), ∃ π : Equiv.Perm (Fin s), ∀ i, C (π i) = perm σ (C i)

theorem perm_mul (σ σ' : Equiv.Perm (Fin n)) (g : Gate n) :
    perm σ' (perm σ g) = perm (σ * σ') g := rfl

theorem perm_one (g : Gate n) : perm 1 g = g := rfl

theorem perm_iterate (σ : Equiv.Perm (Fin n)) (m : ℕ) (g : Gate n) :
    (perm σ)^[m] g = perm (σ ^ m) g := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, perm_mul, ← pow_succ']

theorem perm_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (perm σ) := by
  intro g h e
  have e1 : (perm σ⁻¹ (perm σ g)) = perm σ⁻¹ (perm σ h) := by rw [e]
  simpa [perm_mul] using e1

theorem dot_perm {K : Type} [CommRing K] (σ : Equiv.Perm (Fin n)) (a : Fin n → K) (x : Cube n)
    (hx : ∀ j, x (σ j) = x j) : dot (a ∘ σ) x = dot a x := by
  simp only [dot, Function.comp_apply]
  rw [← Equiv.sum_comp σ (fun l => if x l then a l else 0)]
  apply sum_congr rfl; intro j _; rw [hx]

theorem perm_eval (σ : Equiv.Perm (Fin n)) (g : Gate n) (x : Cube n)
    (hx : ∀ j, x (σ j) = x j) : (perm σ g).eval x = g.eval x := by
  simp only [Gate.eval, perm, dot_perm σ _ x hx]

theorem fiber_card (C : Fin s → Gate n) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin s))
    (hπ : ∀ i, C (π i) = perm σ (C i)) (g : Gate n) :
    (univ.filter (fun i => C i = perm σ g)).card = (univ.filter (fun i => C i = g)).card := by
  symm
  apply Finset.card_bij (fun i _ => π i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [hπ, hi]
  · intro i _ j _ h; exact π.injective h
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    refine ⟨π.symm j, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    apply perm_injective σ
    rw [← hπ, Equiv.apply_symm_apply, hj]

/-- Modulo p only the gates fixed by σ contribute at σ-invariant inputs. -/
theorem channel_fixed (C : Fin s → Gate n) (hsym : Symmetric C) {p r : ℕ} [Fact p.Prime]
    (σ : Equiv.Perm (Fin n)) (hσ : σ ^ p ^ r = 1) (x : Cube n) (hx : ∀ j, x (σ j) = x j)
    (φ : ZMod 6 →+ ZMod p) :
    ∑ i, φ ((C i).eval x) =
      ∑ i ∈ univ.filter (fun i => perm σ (C i) = C i), φ ((C i).eval x) := by
  obtain ⟨π, hπ⟩ := hsym σ
  let w (g : Gate n) : ZMod p := ((univ.filter (fun i => C i = g)).card : ZMod p) * φ (g.eval x)
  have hfib : ∀ t : Finset (Fin s), ∑ i ∈ t, φ ((C i).eval x) =
      ∑ g, ((t.filter (fun i => C i = g)).card : ZMod p) * φ (g.eval x) := by
    intro t
    rw [← Finset.sum_fiberwise t C (fun i => φ ((C i).eval x))]
    apply sum_congr rfl; intro g _
    rw [sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]), sum_const, nsmul_eq_mul]
  have key := sum_fixed (perm σ) (by funext g; rw [perm_iterate, hσ, perm_one]; rfl) w
    (fun g => by simp only [w]; rw [fiber_card C σ π hπ, perm_eval σ g x hx])
  rw [hfib univ, hfib]
  simp only [w] at key
  rw [key, sum_filter]
  apply sum_congr rfl; intro g _
  by_cases hg : perm σ g = g
  · rw [if_pos hg]
    congr 3
    ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨by rw [h, hg], h⟩
    · intro h; exact h.2
  · rw [if_neg hg, show (univ.filter (fun i => perm σ (C i) = C i)).filter (fun i => C i = g) = ∅ by
      ext i; simp only [mem_filter, mem_univ, true_and, Finset.not_mem_empty, iff_false]
      rintro ⟨h1, rfl⟩; exact hg h1]
    simp

def cycFun (q L j : ℕ) : ℕ := if j < L then j / q * q + (j % q + 1) % q else j

theorem block_lt {q B j m : ℕ} (hj : j < q * B) (hm : m < q) :
    j / q * q + m < q * B := by
  have h1 : j / q < B := Nat.div_lt_of_lt_mul hj
  have h2 : j / q * q + m < (j / q + 1) * q := by rw [add_mul, one_mul]; omega
  calc j / q * q + m < (j / q + 1) * q := h2
    _ ≤ B * q := Nat.mul_le_mul_right q h1
    _ = q * B := mul_comm _ _

theorem block_div {q j m : ℕ} (hq : 0 < q) (hm : m < q) : (j / q * q + m) / q = j / q := by
  rw [add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hm, zero_add]

theorem block_mod {q j m : ℕ} (hm : m < q) : (j / q * q + m) % q = m := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

theorem cycFun_iter {q B : ℕ} (hq : 0 < q) (m j : ℕ) :
    (cycFun q (q * B))^[m] j =
      if j < q * B then j / q * q + (j % q + m) % q else j := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero, Nat.mod_mod]
    split_ifs <;> simp [Nat.div_add_mod']
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hj : j < q * B
    · have hlt := block_lt hj (Nat.mod_lt (j % q + m) hq)
      simp only [hj, if_true, cycFun, hlt]
      rw [block_div hq (Nat.mod_lt _ hq), block_mod (Nat.mod_lt _ hq)]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    · simp [hj, cycFun]

theorem cycFun_lt {q B n : ℕ} (hq : 0 < q) (hL : q * B ≤ n) (j : ℕ) (hj : j < n) :
    cycFun q (q * B) j < n := by
  unfold cycFun
  split_ifs with h
  · exact lt_of_lt_of_le (block_lt h (Nat.mod_lt _ hq)) hL
  · exact hj

def cycEnd (q B n : ℕ) (hq : 0 < q) (hL : q * B ≤ n) (j : Fin n) : Fin n :=
  ⟨cycFun q (q * B) j, cycFun_lt hq hL j j.2⟩

theorem cycEnd_iter {q B n : ℕ} (hq : 0 < q) (hL : q * B ≤ n) (m : ℕ) (j : Fin n) :
    ((cycEnd q B n hq hL)^[m] j).val = (cycFun q (q * B))^[m] j.val := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl

theorem cycEnd_period {q B n : ℕ} (hq : 0 < q) (hL : q * B ≤ n) :
    (cycEnd q B n hq hL)^[q] = id := by
  funext j
  apply Fin.ext
  rw [cycEnd_iter, cycFun_iter hq]
  split_ifs
  · simp [Nat.div_add_mod']
  · rfl

def cyc (q B n : ℕ) (hq : 0 < q) (hL : q * B ≤ n) : Equiv.Perm (Fin n) where
  toFun := cycEnd q B n hq hL
  invFun := (cycEnd q B n hq hL)^[q - 1]
  left_inv j := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hq,
      cycEnd_period]; rfl
  right_inv j := by
    rw [← Function.iterate_succ_apply' (cycEnd q B n hq hL), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hq, cycEnd_period]; rfl

theorem cyc_pow {q B n : ℕ} (hq : 0 < q) (hL : q * B ≤ n) : cyc q B n hq hL ^ q = 1 := by
  ext j
  rw [Equiv.Perm.coe_pow]
  change ((cycEnd q B n hq hL)^[q] j).val = j.val
  rw [cycEnd_period]; rfl

/-- Indicator of the first L inputs. -/
def front (L : ℕ) : Cube n := fun j => decide (j.val < L)

theorem front_inv {q B n : ℕ} (hq : 0 < q) (hL : q * B ≤ n) (j : Fin n) :
    front (q * B) (cyc q B n hq hL j) = front (q * B) j := by
  simp only [front, cyc, Equiv.coe_fn_mk, cycEnd, cycFun]
  split_ifs with h
  · simp [h, block_lt h (Nat.mod_lt _ hq)]
  · rfl

theorem origin_inv (σ : Equiv.Perm (Fin n)) (j : Fin n) : origin n (σ j) = origin n j := rfl

def row (g : Gate n) (j : Fin n) : Bit × Trit := (g.a j, g.b j)

theorem fixed_block {q B n : ℕ} (hq : 0 < q) (hL : q * B ≤ n) (g : Gate n)
    (hg : perm (cyc q B n hq hL) g = g) (j j' : Fin n) (hj : j.val < q * B)
    (hb : j.val / q = j'.val / q) : row g j' = row g j := by
  have hinv : ∀ m (l : Fin n), row g ((cycEnd q B n hq hL)^[m] l) = row g l := by
    intro m
    induction m with
    | zero => intro l; rfl
    | succ m ih =>
      intro l
      rw [Function.iterate_succ_apply']
      have ha := congrArg Gate.a hg
      have hb' := congrArg Gate.b hg
      simp only [perm] at ha hb'
      have e1 := congrFun ha ((cycEnd q B n hq hL)^[m] l)
      have e2 := congrFun hb' ((cycEnd q B n hq hL)^[m] l)
      simp only [Function.comp_apply] at e1 e2
      simp only [row, cyc, Equiv.coe_fn_mk] at e1 e2 ⊢
      rw [e1, e2]
      exact ih l
  have hm : (cycEnd q B n hq hL)^[j'.val % q + q - j.val % q] j = j' := by
    apply Fin.ext
    rw [cycEnd_iter, cycFun_iter hq, if_pos hj]
    have h1 : (j.val % q + (j'.val % q + q - j.val % q)) % q = j'.val % q := by
      have := Nat.mod_lt j.val hq
      rw [show j.val % q + (j'.val % q + q - j.val % q) = j'.val % q + q by omega,
        Nat.add_mod_right, Nat.mod_mod]
    rw [h1, hb, Nat.div_add_mod']
  rw [← hm, hinv]

def dev (g : Gate n) (v : Bit × Trit) : ℕ := (univ.filter (fun j => row g j ≠ v)).card

theorem fixed_const {q B n k : ℕ} (hq : 0 < q) (hL : q * B ≤ n) (g : Gate n)
    (hg : perm (cyc q B n hq hL) g = g) (v : Bit × Trit) (hv : dev g v ≤ k) (hk : k < q)
    (j : Fin n) (hj : j.val < q * B) : row g j = v := by
  by_contra hne
  let blk : Fin q → Fin n := fun m =>
    ⟨j.val / q * q + m.val, lt_of_lt_of_le (block_lt hj m.2) hL⟩
  have hinj : Function.Injective blk := by
    intro m m' h
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [blk] at this
    omega
  have hsub : univ.image blk ⊆ univ.filter (fun l => row g l ≠ v) := by
    intro l hl
    obtain ⟨m, _, rfl⟩ := mem_image.mp hl
    simp only [mem_filter, mem_univ, true_and]
    rw [fixed_block hq hL g hg j (blk m) hj
      (by simp only [blk]; rw [block_div hq m.2])]
    exact hne
  have := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
  exact absurd (lt_of_lt_of_le hk this) (not_lt.mpr hv)

theorem card_front (L : ℕ) (hL : L ≤ n) :
    (univ.filter (fun j : Fin n => j.val < L)).card = L := by
  have : (univ.filter (fun j : Fin n => j.val < L)).map Fin.valEmbedding = range L := by
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← card_map, this, card_range]

theorem dot_front_const {K : Type} [CommRing K] (a : Fin n → K) (c : K) (L : ℕ) (hL : L ≤ n)
    (h : ∀ j : Fin n, j.val < L → a j = c) : dot a (front L) = (L : K) * c := by
  simp only [dot, front, decide_eq_true_eq]
  rw [← sum_filter, sum_congr rfl (fun j hj => h j (mem_filter.mp hj).2), sum_const,
    card_front L hL, nsmul_eq_mul]

theorem fixed_eval {q B n k : ℕ} (hq : 0 < q) (hL : q * B ≤ n) (g : Gate n)
    (hg : perm (cyc q B n hq hL) g = g) (v : Bit × Trit) (hv : dev g v ≤ k) (hk : k < q)
    (h2 : (q * B : Bit) = 0) (h3 : (q * B : Trit) = 0) :
    g.eval (front (q * B)) = g.eval (origin n) := by
  have hc := fixed_const hq hL g hg v hv hk
  have ea : dot g.a (front (q * B)) = 0 := by
    rw [dot_front_const g.a v.1 _ hL (fun j hj => congrArg Prod.fst (hc j hj))]
    push_cast; rw [h2, zero_mul]
  have eb : dot g.b (front (q * B)) = 0 := by
    rw [dot_front_const g.b v.2 _ hL (fun j hj => congrArg Prod.snd (hc j hj))]
    push_cast; rw [h3, zero_mul]
  have e0a : dot g.a (origin n) = 0 := by simp [dot, origin]
  have e0b : dot g.b (origin n) = 0 := by simp [dot, origin]
  simp only [Gate.eval, ea, eb, e0a, e0b]

theorem channel_zero (C : Fin s → Gate n) (hsym : Symmetric C) {p r q B k : ℕ} [Fact p.Prime]
    (hq : q = p ^ r) (hpos : 0 < q) (hL : q * B ≤ n) (hk : k < q)
    (hdev : ∀ i, ∃ v, dev (C i) v ≤ k)
    (h2 : (q * B : Bit) = 0) (h3 : (q * B : Trit) = 0) (φ : ZMod 6 →+ ZMod p) :
    φ (score C (front (q * B))) = 0 := by
  let σ := cyc q B n hpos hL
  have hσ : σ ^ p ^ r = 1 := hq ▸ cyc_pow hpos hL
  have e1 := channel_fixed C hsym σ hσ (front (q * B)) (front_inv hpos hL) φ
  have e0 := channel_fixed C hsym σ hσ (origin n) (origin_inv σ) φ
  unfold score
  rw [map_sub, map_sum, map_sum, e1]
  change _ - ∑ i, φ ((C i).eval (origin n)) = 0
  rw [e0, sub_eq_zero]
  apply sum_congr rfl
  intro i hi
  obtain ⟨v, hv⟩ := hdev i
  rw [fixed_eval hpos hL (C i) (mem_filter.mp hi).2 v hv hk h2 h3]

/-- **Core theorem.** A symmetric circuit whose gate rows are constant outside k positions does
not compute AND when 2ʳ, 3ᵗ > k and 2ʳ3ᵗ ≤ n. -/
theorem not_solves (C : Fin s → Gate n) (hsym : Symmetric C) {k r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hk2 : k < 2 ^ r) (hk3 : k < 3 ^ t) (hL : 2 ^ r * 3 ^ t ≤ n)
    (hdev : ∀ i, ∃ v, dev (C i) v ≤ k) : ¬ Solves C := by
  intro hC
  have h2 : ((2 ^ r * 3 ^ t : ℕ) : Bit) = 0 := by
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have h3 : ((2 ^ r * 3 ^ t : ℕ) : Trit) = 0 := by
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have z2 := channel_zero C hsym (p := 2) (r := r) (B := 3 ^ t) rfl (by positivity) hL hk2 hdev
    (by exact_mod_cast h2) (by exact_mod_cast h3) to2.toAddMonoidHom
  have hL' : 3 ^ t * 2 ^ r ≤ n := by rw [mul_comm]; exact hL
  have z3 := channel_zero C hsym (p := 3) (r := t) (B := 2 ^ r) rfl (by positivity) hL' hk3 hdev
    (by rw [mul_comm]; exact_mod_cast h2) (by rw [mul_comm]; exact_mod_cast h3)
    to3.toAddMonoidHom
  rw [mul_comm (3 ^ t)] at z3
  have hiso := (hC (front (2 ^ r * 3 ^ t))).mp ⟨z2, z3⟩
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hL
  have := congrFun hiso ⟨0, hpos⟩
  simp [front, origin] at this

theorem orbit_row (C : Fin s → Gate n) (hsym : Symmetric C) (i : Fin s) (c : Bit × Trit) :
    n.choose (univ.filter (fun j => row (C i) j = c)).card ≤ s := by
  let M (l : Fin s) := univ.filter (fun j => row (C l) j = c)
  have sub : univ.powersetCard (M i).card ⊆ univ.image M := by
    intro T ht
    have hc := (mem_powersetCard.mp ht).2
    have he : Fintype.card (T : Set (Fin n)) = Fintype.card (M i : Set (Fin n)) := by
      simpa using hc
    let e := Fintype.equivOfCardEq he
    let e' := Fintype.equivOfCardEq (show Fintype.card ((T : Set (Fin n))ᶜ : Set (Fin n)) =
      Fintype.card ((M i : Set (Fin n))ᶜ : Set (Fin n)) by
        rw [Fintype.card_compl_set, Fintype.card_compl_set, he])
    obtain ⟨σ, hσ⟩ := (Equiv.Set.compl e).symm e'
    obtain ⟨π, hπ⟩ := hsym σ
    have iff' (l : Fin n) : σ l ∈ M i ↔ l ∈ T := by
      constructor
      · intro hl
        obtain ⟨x, hx⟩ := e.surjective ⟨σ l, hl⟩
        have hxl : x.val = l := σ.injective ((hσ x).trans (congrArg Subtype.val hx))
        exact hxl ▸ x.property
      · intro hl
        have h' := hσ ⟨l, hl⟩
        exact h'.symm ▸ (e ⟨l, hl⟩).property
    apply mem_image.mpr
    refine ⟨π i, mem_univ _, ?_⟩
    ext l
    have hr : row (C (π i)) l = row (C i) (σ l) := by rw [hπ]; rfl
    simpa [M, hr] using iff' l
  have hh := (card_le_card sub).trans card_image_le
  simpa [M, card_powersetCard] using hh

theorem dev_small (C : Fin s → Gate n) (hsym : Symmetric C) {k : ℕ} (hk : 6 * k < n)
    (hs : s < n.choose (k + 1)) (i : Fin s) : ∃ v, dev (C i) v ≤ k := by
  let cnt (v : Bit × Trit) := (univ.filter (fun j => row (C i) j = v)).card
  have htot : ∑ v, cnt v = n := by
    simp only [cnt]
    rw [← card_eq_sum_card_fiberwise (fun j _ => mem_univ (row (C i) j)), card_univ,
      Fintype.card_fin]
  have hbig : ∃ v, k < cnt v := by
    by_contra! h
    have : ∑ v, cnt v ≤ ∑ _v : Bit × Trit, k := sum_le_sum fun v _ => h v
    rw [htot, sum_const, card_univ] at this
    simp at this
    omega
  obtain ⟨v, hv⟩ := hbig
  refine ⟨v, ?_⟩
  have hsplit : dev (C i) v + cnt v = n := by
    simp only [dev, cnt]
    rw [add_comm, filter_card_add_filter_neg_card_eq_card, card_univ, Fintype.card_fin]
  by_contra hd
  push_neg at hd
  have h1 := choose_interval (n := n) (k := k + 1) (m := cnt v) (by omega) (by omega)
  have h2 : n.choose (cnt v) ≤ s := orbit_row C hsym i v
  omega

/-- **Symmetric lower bound.** Every symmetric depth-two MOD6 circuit computing AND on n ≥ 12
inputs has at least C(n, ⌊√(n/6)⌋+1) gates, that is 2^(Ω(√n log n)). -/
theorem symmetric_lower (C : Fin s → Gate n) (hsym : Symmetric C) (hC : Solves C)
    (hn : 12 ≤ n) : n.choose (Nat.sqrt (n / 6) + 1) ≤ s := by
  set k := Nat.sqrt (n / 6) with hk
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.le_sqrt]; omega
  have hkk : k * k ≤ n / 6 := Nat.sqrt_le (n / 6)
  have hk6 : 6 * k < n := by
    rcases Nat.lt_or_ge k 2 with h | h
    · omega
    · have : k < k * k := by nlinarith
      omega
  by_contra hs
  push_neg at hs
  have hdev := dev_small C hsym hk6 hs
  have hk0 : k ≠ 0 := by omega
  have a2 := Subexp.expo_lt 2 k (by norm_num)
  have a3 := Subexp.expo_lt 3 k (by norm_num)
  have b2 := Subexp.expo_le 2 k hk0
  have b3 := Subexp.expo_le 3 k hk0
  have hL : 2 ^ Subexp.expo 2 k * 3 ^ Subexp.expo 3 k ≤ n := by
    calc 2 ^ Subexp.expo 2 k * 3 ^ Subexp.expo 3 k ≤ (2 * k) * (3 * k) := Nat.mul_le_mul b2 b3
      _ = 6 * (k * k) := by ring
      _ ≤ 6 * (n / 6) := Nat.mul_le_mul_left 6 hkk
      _ ≤ n := Nat.mul_div_le n 6
  exact not_solves C hsym (by simp [Subexp.expo]) (by simp [Subexp.expo]) a2 a3 hL hdev hC
section Standard

/-- Permute the inputs read by a `MOD6` gate. -/
def permMOD (σ : Equiv.Perm (Fin n)) (g : MOD6 n) : MOD6 n := ⟨g.wire ∘ σ, g.bias, g.accept, g.weight⟩

/-- A `MOD6` circuit is symmetric when every permutation of the inputs permutes its gates. -/
def SymmetricMOD (C : Fin s → MOD6 n) :=
  ∀ σ : Equiv.Perm (Fin n), ∃ π : Equiv.Perm (Fin s), ∀ i, C (π i) = permMOD σ (C i)

theorem translate_perm (σ : Equiv.Perm (Fin n)) (g : MOD6 n) :
    translate (permMOD σ g) = perm σ (translate g) := by
  have h : ∑ i, g.wire (σ i) = ∑ i, g.wire i := Equiv.sum_comp σ _
  simp only [translate, permMOD, perm, Function.comp_apply, h]
  rfl

theorem translate_symmetric (C : Fin s → MOD6 n) (hsym : SymmetricMOD C) :
    Symmetric (translate ∘ C) := fun σ => by
  obtain ⟨π, hπ⟩ := hsym σ
  exact ⟨π, fun i => by simp only [Function.comp_apply, hπ, translate_perm]⟩

/-- Symmetric depth-two MOD6∘MOD6 circuits for AND need `C(n, ⌊√(n/6)⌋+1)` gates. -/
theorem standard_lower (C : Fin s → MOD6 n) (hsym : SymmetricMOD C) (hC : ComputesAND C)
    (hn : 12 ≤ n) : n.choose (Nat.sqrt (n / 6) + 1) ≤ s :=
  symmetric_lower _ (translate_symmetric C hsym) (translate_and C hC) hn
end Standard
end CC2.SymmetricBound
end
