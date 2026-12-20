module

public import Mathlib.FieldTheory.Finite.Basic
public import Spectra.Permutation

/-!
# From finite fields to the collision constructions

The square root is inverse Frobenius. Enumerating the units requires only their
cardinality. In particular we make no choice of a primitive element here.
-/

@[expose] public section

namespace Spectra.Bridge

variable {L : Type} [Field L] [Finite L] [CharP L 2] {e m : ℕ}

noncomputable local instance binary : BF L where
  eqD := Classical.typeDecidableEq L
  nontriv := one_ne_zero
  az := add_zero
  ac := add_comm
  aa := add_assoc
  xx := CharTwo.add_self_eq_zero
  mz := mul_zero
  mo := mul_one
  mc := mul_comm
  ma := mul_assoc
  md := mul_add
  mi := fun _ => mul_inv_cancel₀
  root := (frobeniusEquiv L 2).symm
  root_ok x := by
    rw [← pow_two]
    exact (frobeniusEquiv L 2).apply_symm_apply x

noncomputable def presentation (card : Nat.card L = (2 ^ e) ^ m) :
    Short.Presentation L e m := by
  let n := 2 ^ (e * m) - 1
  let f : Fin n ≃ Lˣ := (Finite.equivFinOfCardEq (by
    rw [Nat.card_units, card, ← pow_mul])).symm
  refine ⟨fun i => if h : i < n then ↑(f ⟨i, h⟩) else 0, ?_, ?_, ?_⟩
  · intro i hi
    rw [dite_eq_left hi]
    exact (f _).ne_zero
  · intro i j hi hj hij
    rw [dite_eq_left hi, dite_eq_left hj] at hij
    exact congrArg Fin.val (f.injective (Units.ext hij))
  · intro y hy
    obtain ⟨i, h⟩ := f.surjective (Units.mk0 y hy)
    exact ⟨i.val, i.isLt, by rw [dite_eq_left i.isLt, Fin.eta, h]; rfl⟩

theorem power (x : L) (n : ℕ) : P x n = x ^ n := by
  induction n with
  | zero => rw [pz, pow_zero]
  | succ n ih => rw [ps, ih, pow_succ]

theorem expand (e : ℕ) (x : L) :
    Short.polynomial e x = x + x ^ 4 + x ^ (2 * 2 ^ e + 2) := by
  unfold Short.polynomial sq
  rw [power, ← pow_two, mul_pow, add_pow_char, mul_add,
    pow_add, Nat.mul_comm 2, pow_mul, mul_comm (x ^ 2) ((x ^ 2 ^ e) ^ 2),
    ← pow_add, add_comm _ (x ^ (2 + 2)), add_assoc]

theorem expandV (e ℓ : ℕ) (x : L) :
    V e ℓ x = x + (x ^ (ℓ - 1) * (x ^ (2 ^ e) - x)) ^ 2 := by
  rw [V, sq, power, power, CharTwo.sub_eq_add, pow_two]

theorem spectrum (he : 2 ≤ e) (hm : 1 ≤ m) (card : Nat.card L = (2 ^ e) ^ m) :
    Function.Bijective (fun x : L => x + x ^ 4 + x ^ (2 * 2 ^ e + 2)) ↔ m = 1 := by
  have h := exactSharp (presentation card) (by omega) hm
  simp only [expand] at h
  exact ⟨fun f => h.mp (fun _ _ hxy => f.1 hxy), fun hm' =>
    let hi : Function.Injective (fun x : L => x + x ^ 4 + x ^ (2 * 2 ^ e + 2)) :=
      fun {_ _} => h.mpr hm' _ _
    ⟨hi, Finite.injective_iff_surjective.mp hi⟩⟩

theorem collision (he : 2 ≤ e) (hm : 1 < m) {ℓ : ℕ}
    (hl : 1 < ℓ) (dvd : ℓ ∣ 2 ^ e - 1) (card : Nat.card L = (2 ^ e) ^ m) :
    let v := fun x : L => x + (x ^ (ℓ - 1) * (x ^ (2 ^ e) - x)) ^ 2
    ∃ x y : L, x ≠ y ∧ v x = v y := by
  obtain ⟨c⟩ := vCollision (presentation card) he hm hl dvd
  exact ⟨c.x, c.y, c.apart, (expandV e ℓ c.x).symm.trans (c.same.trans (expandV e ℓ c.y))⟩

end Spectra.Bridge
