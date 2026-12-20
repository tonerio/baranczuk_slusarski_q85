module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Question 8.5 of Barańczuk and Ślusarski, arXiv:2607.20829v1

The positive extension degrees are indexed by m, with q = 2^e.
Both spectrum computations are unconditional.
-/

@[expose] public section

namespace Question85
open Polynomial

set_option warn.sorry false

/-- The trinomial permutes exactly the base field. -/
theorem sharp_spectrum (e m : ℕ) (he : 2 ≤ e) (hm : 1 ≤ m)
    (L : Type) [Field L] [Finite L] [CharP L 2] (card : Nat.card L = (2 ^ e) ^ m) :
    Function.Bijective (fun x : L => x + x ^ 4 + x ^ (2 * 2 ^ e + 2)) ↔ m = 1 := by
  sorry

/-- The same polynomial has derivative one, degree 2(q+1), fixes the base
field pointwise and has the stated spectrum under every scalar extension. -/
theorem sharp_mock (e : ℕ) (he : 2 ≤ e)
    (F : Type) [Field F] [Finite F] [CharP F 2] (card : Nat.card F = 2 ^ e) :
    let q := 2 ^ e
    let P : Polynomial F := X + X ^ 4 + X ^ (2 * q + 2)
    derivative P = 1 ∧ P.natDegree = 2 * (q + 1) ∧ (∀ x : F, P.eval x = x) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L : Type) [Field L] [Finite L] [CharP L 2],
        Nat.card L = q ^ m → ∀ ι : F →+* L,
          (Function.Bijective (fun x : L => (P.map ι).eval x) ↔ m = 1) := by
  sorry

/-- Every nontrivial divisor of q−1 gives a collision on every proper extension. -/
theorem v_collision (e m ℓ : ℕ) (he : 2 ≤ e) (hm : 1 < m) (hl : 1 < ℓ)
    (dvd : ℓ ∣ 2 ^ e - 1) (L : Type) [Field L] [Finite L] [CharP L 2]
    (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    let v := fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2
    ∃ x y : L, x ≠ y ∧ v x = v y := by
  sorry

/-- A strengthening of the first part of Question 8.5, with arbitrary divisor ℓ > 1. -/
theorem v_spectrum_of_dvd (e m ℓ : ℕ) (he : 2 ≤ e) (hm : 1 ≤ m) (hl : 1 < ℓ)
    (dvd : ℓ ∣ 2 ^ e - 1) (L : Type) [Field L] [Finite L] [CharP L 2]
    (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    Function.Bijective (fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2) ↔ m = 1 := by
  sorry

/-- Equation (9) with the least prime factor of q−1 has spectrum {1}. -/
theorem v_spectrum (e m : ℕ) (he : 2 ≤ e) (hm : 1 ≤ m)
    (L : Type) [Field L] [Finite L] [CharP L 2] (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    let ℓ := (q - 1).minFac
    Function.Bijective (fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2) ↔ m = 1 := by
  sorry

/-- The six residual cases, indexed by (e,m), with no numerical hypothesis. -/
theorem v_residual (e m : ℕ)
    (cases : (e, m) ∈ ([(2, 5), (2, 7), (3, 5), (4, 5), (5, 5), (7, 5)] : List (ℕ × ℕ)))
    (L : Type) [Field L] [Finite L] [CharP L 2] (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    let ℓ := (q - 1).minFac
    let v := fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2
    ∃ x y : L, x ≠ y ∧ v x = v y := by
  sorry

end Question85
