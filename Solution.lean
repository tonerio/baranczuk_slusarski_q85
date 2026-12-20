module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Derivative

public import Spectra

@[expose] public section

namespace Question85
open Polynomial

/-- The trinomial permutes exactly the base field. -/
theorem sharp_spectrum (e m : ℕ) (he : 2 ≤ e) (hm : 1 ≤ m)
    (L : Type) [Field L] [Finite L] [CharP L 2] (card : Nat.card L = (2 ^ e) ^ m) :
    Function.Bijective (fun x : L => x + x ^ 4 + x ^ (2 * 2 ^ e + 2)) ↔ m = 1 := by
  exact Spectra.Bridge.spectrum he hm card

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
  have hq : 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₄ : (↑(4 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F 2 _).mpr (by decide)
    have hn : (↑(2 * 2 ^ e + 2 : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F 2 _).mpr (dvd_add (dvd_mul_right _ _) dvd_rfl)
    rw [map_add, map_add, derivative_X, derivative_X_pow, derivative_X_pow, h₄, hn,
      map_zero, zero_mul, zero_mul, add_zero, add_zero]
  · have low : ((X : Polynomial F) + X ^ 4).natDegree = 4 := by
      rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X, natDegree_X_pow]
      decide
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow, Nat.mul_add, Nat.mul_one]
    rw [low, natDegree_X_pow]
    omega
  · intro x
    let _ : Fintype F := Fintype.ofFinite F
    have hx : x ^ (2 ^ e) = x := by
      rw [← card, Nat.card_eq_fintype_card, FiniteField.pow_card]
    rw [eval_add, eval_add, eval_X, eval_pow, eval_pow, eval_X, pow_add,
      Nat.mul_comm 2, pow_mul, hx, ← pow_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro m hm L _ _ _ hL ι
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, eval_add, eval_pow, eval_X]
    exact sharp_spectrum e m he hm L hL

/-- Every nontrivial divisor of q−1 gives a collision on every proper extension. -/
theorem v_collision (e m ℓ : ℕ) (he : 2 ≤ e) (hm : 1 < m) (hl : 1 < ℓ)
    (dvd : ℓ ∣ 2 ^ e - 1) (L : Type) [Field L] [Finite L] [CharP L 2]
    (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    let v := fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2
    ∃ x y : L, x ≠ y ∧ v x = v y := by
  exact Spectra.Bridge.collision he hm hl dvd card

/-- A strengthening of the first part of Question 8.5, with arbitrary divisor ℓ > 1. -/
theorem v_spectrum_of_dvd (e m ℓ : ℕ) (he : 2 ≤ e) (hm : 1 ≤ m) (hl : 1 < ℓ)
    (dvd : ℓ ∣ 2 ^ e - 1) (L : Type) [Field L] [Finite L] [CharP L 2]
    (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    Function.Bijective (fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2) ↔ m = 1 := by
  intro q
  constructor
  · intro perm
    by_contra ne
    obtain ⟨x, y, hxy, same⟩ := v_collision e m ℓ he (by omega) hl dvd L card
    exact hxy (perm.1 same)
  · intro one
    have hq : Nat.card L = q := by rw [card, one, pow_one]
    let _ : Fintype L := Fintype.ofFinite L
    have hv : (fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2) = id := by
      funext x
      have hx : x ^ q = x := by rw [← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
      simp only [hx, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, id_eq]
    rw [hv]
    exact Function.bijective_id

/-- Equation (9) with the least prime factor of q−1 has spectrum {1}. -/
theorem v_spectrum (e m : ℕ) (he : 2 ≤ e) (hm : 1 ≤ m)
    (L : Type) [Field L] [Finite L] [CharP L 2] (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    let ℓ := (q - 1).minFac
    Function.Bijective (fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2) ↔ m = 1 := by
  have h : 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  exact v_spectrum_of_dvd e m _ he hm
    (Nat.minFac_prime (by omega)).one_lt (Nat.minFac_dvd _) L card

/-- The six residual cases, indexed by (e,m), with no numerical hypothesis. -/
theorem v_residual (e m : ℕ)
    (cases : (e, m) ∈ ([(2, 5), (2, 7), (3, 5), (4, 5), (5, 5), (7, 5)] : List (ℕ × ℕ)))
    (L : Type) [Field L] [Finite L] [CharP L 2] (card : Nat.card L = (2 ^ e) ^ m) :
    let q := 2 ^ e
    let ℓ := (q - 1).minFac
    let v := fun x : L => x + (x ^ (ℓ - 1) * (x ^ q - x)) ^ 2
    ∃ x y : L, x ≠ y ∧ v x = v y := by
  have small : 2 ≤ e ∧ 1 < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at cases
    omega
  have h : 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) small.1
  exact v_collision e m _ small.1 small.2
    (Nat.minFac_prime (by omega)).one_lt (Nat.minFac_dvd _) L card

end Question85
