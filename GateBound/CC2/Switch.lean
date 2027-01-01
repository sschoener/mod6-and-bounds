import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CC2.Degree
import CC2.Model
open Finset
open scoped Classical
namespace CC2
variable {n t N e p d D M r : ℕ} {K L : Type} [Field K] [Field L]

/-- t disjoint copies of a word of length N, possibly with zero padding.
The predicate lists precisely the properties of the embedding used below. -/
structure Copies (n t N : ℕ) where
  send : Cube N → Cube t → Cube n
  off : ∀ y, send y (origin t) = origin n
  zero : ∀ u, send (origin N) u = origin n
  active : ∀ y u, send y u = origin n → y = origin N ∨ u = origin t

def blocks (t N : ℕ) : Copies (t*N) t N where
  send y u i := u (finProdFinEquiv.symm i).1 && y (finProdFinEquiv.symm i).2
  off _ := by ext; simp [origin]
  zero _ := by ext; simp [origin]
  active y u h := by
    by_contra! hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn.1
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn.2
    have := congrFun h (finProdFinEquiv (j,i))
    simp [origin] at hi hj
    simp [origin,hi,hj] at this

/-- Vanishing of r linear measurements costs at most r·p in degree. -/
theorem kernel_degree (A : Fin r → Fin n → K) (p : ℕ) :
    Low (r*p) (∏ i, (1 - (dot (A i))^p)) := by
  have onegate (i : Fin r) : Low p (1 - dot (A i)^p) := by
    have h := Low.prod (univ : Finset (Fin p)) (fun _ => dot (A i)) (fun _ _ => Low.dot _)
    simp only [prod_const, card_univ, Fintype.card_fin, mul_one] at h
    exact (Low.const 1).sub h
  simpa only [card_univ, Fintype.card_fin] using Low.prod univ
    (fun i => 1 - dot (A i)^p) (fun i _ => onegate i)
end CC2
