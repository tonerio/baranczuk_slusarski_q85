module

public import Spectra.Isolation
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the bottom block of a Hermite exponent

Write q = 2^e = ℓρ + 1. Of the bit allocations of ρ, only the one
assigning every bit to the middle term can extend a hit at twice the
multiplicative group order. This will let us raise m by one at a time.
-/

@[expose] public section

namespace Spectra.Arith

/-- Cut each of the three masks at the same bit position. -/
theorem splitAt {k a i j : ℕ} (w : Split k a i j) (e : ℕ) :
    ∃ h a' i' j' t x y z,
      k = 2^e*h+t ∧ a = 2^e*a'+x ∧ i = 2^e*i'+y ∧ j = 2^e*j'+z ∧
      t < 2^e ∧ Split h a' i' j' ∧ Split t x y z := by
  induction e generalizing k a i j with
  | zero => exact ⟨k, a, i, j, 0, 0, 0, 0, by simp, by simp, by simp, by simp,
      by decide, w, .nil⟩
  | succ e ih =>
    cases w with
    | nil => exact ⟨0, 0, 0, 0, 0, 0, 0, 0, rfl, rfl, rfl, rfl, Nat.pow_pos (by decide),
        .nil, .nil⟩
    | skip w =>
      obtain ⟨h, a', i', j', t, x, y, z, hk, ha, hi, hj, lt, u, v⟩ := ih w
      rw [hk, ha, hi, hj, liftHalf, liftHalf, liftHalf, liftHalf]
      exact ⟨h, a', i', j', _, _, _, _, rfl, rfl, rfl, rfl,
        by rw [powStep]; omega, u, .skip v⟩
    | left w =>
      obtain ⟨h, a', i', j', t, x, y, z, hk, ha, hi, hj, lt, u, v⟩ := ih w
      rw [hk, ha, hi, hj, liftHalf, liftHalf, liftHalf, liftHalf]
      exact ⟨h, a', i', j', _, _, _, _, by omega, by omega, rfl, rfl,
        by rw [powStep]; omega, u, .left v⟩
    | mid w =>
      obtain ⟨h, a', i', j', t, x, y, z, hk, ha, hi, hj, lt, u, v⟩ := ih w
      rw [hk, ha, hi, hj, liftHalf, liftHalf, liftHalf, liftHalf]
      exact ⟨h, a', i', j', _, _, _, _, by omega, rfl, by omega, rfl,
        by rw [powStep]; omega, u, .mid v⟩
    | right w =>
      obtain ⟨h, a', i', j', t, x, y, z, hk, ha, hi, hj, lt, u, v⟩ := ih w
      rw [hk, ha, hi, hj, liftHalf, liftHalf, liftHalf, liftHalf]
      exact ⟨h, a', i', j', _, _, _, _, by omega, rfl, rfl, by omega,
        by rw [powStep]; omega, u, .right v⟩

/-- The largest power L of two in ρ satisfies q + 2L ≤ 2ℓL. Indeed
2L divides q and q is strictly below the multiple 2ℓL. -/
theorem leadingBit {e ℓ ρ : ℕ} (hl : 2 < ℓ) (hp : 0 < ρ) (eq : ℓ*ρ + 1 = 2^e) :
    ∃ s, 2^s ≤ ρ ∧ 2^e + 2*2^s ≤ 2*ℓ*2^s := by
  let s := Nat.log 2 ρ
  have lo : 2^s ≤ ρ := Nat.pow_log_le_self _ hp.ne'
  have hi : ρ < 2^s * 2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ρ
  have lt : ρ < 2^e := by nlinarith
  have se : s + 1 ≤ e := Nat.log_lt_of_lt_pow hp.ne' lt
  obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 2 se
  rw [pow_succ] at ht
  have h : 2^e < 2*ℓ*2^s := by nlinarith
  have tl : t < ℓ := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^s * 2)
    nlinarith
  exact ⟨s, lo, by nlinarith [Nat.mul_le_mul_left (2^s * 2) tl]⟩

/-- A submask taking the leading bit overshoots q. A submask missing
it leaves at least L to the two other masks and undershoots q. -/
theorem lowUnique {e ℓ ρ x y z : ℕ} (hl : 2 < ℓ) (hp : 0 < ρ)
    (eq : ℓ*ρ + 1 = 2^e) (w : Split ρ x y z)
    (dv : 2^e ∣ (2*ℓ-1)*x + 2*z) : x = 0 ∧ y = ρ ∧ z = 0 := by
  obtain ⟨sum, free⟩ := pack w
  obtain ⟨s, lo, bound⟩ := leadingBit hl hp eq
  have ls : 0 < 2^s := Nat.pow_pos (by decide)
  have hw : 2*ℓ-1+1 = 2*ℓ := by omega
  have upper : (2*ℓ-1)*x + 2*z < 2*2^e := by
    nlinarith [Nat.mul_le_mul_left (2*ℓ-1) (show x + z ≤ ρ by omega)]
  obtain ⟨t, ht⟩ := dv
  have tt : t < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^e)
    nlinarith
  have zero : t = 0 := by
    by_contra hn
    rw [show t = 1 by omega, mul_one] at ht
    by_cases hx : 2^s ≤ x
    · nlinarith [Nat.mul_le_mul_left (2*ℓ-1) hx]
    · have h : 2^s ≤ y + z := by
        by_contra! hy
        have := free.top s (by omega) hy
        omega
      nlinarith [Nat.mul_le_mul_left (2*ℓ-1-2) h, congrArg (fun n => (2*ℓ-1)*n) sum]
  rw [zero, mul_zero] at ht
  have h : x ≤ (2*ℓ-1)*x := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- If a hit at 2(qN+r) occurs after padding, remove the forced bottom
block and recover a hit at 2N in the previous degree. -/
theorem peel {e ℓ ρ r N k a i j : ℕ} (hl : 2 < ℓ) (hp : 0 < ρ)
    (hr : ℓ*ρ = r) (hq : r+1 = 2^e) (w : Split (2^e*k+ρ) a i j)
    (hit : E (2*ℓ) (2*ℓ+2*r) a i j = 2 * (2^e*N+r)) :
    ∃ a' i' j', Split k a' i' j' ∧ E (2*ℓ) (2*ℓ+2*r) a' i' j' = 2*N ∧
      a = 2^e*a' ∧ i = 2^e*i'+ρ ∧ j = 2^e*j' := by
  obtain ⟨h, a', i', j', t, x, y, z, hk, ha, hi, hj, lt, u, v⟩ := splitAt w e
  have pl : ρ < 2^e := by nlinarith
  have et := lowEq pl lt hk
  subst t
  have ek := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
    (Nat.add_right_cancel hk)
  subst h
  have sum := (pack v).1
  let H := E (2*ℓ) (2*ℓ+2*r) a' i' j'
  have expansion : 2^e * H + E (2*ℓ) (2*ℓ+2*r) x y z = 2 * (2^e*N+r) := by
    rw [← hit, ha, hi, hj]
    unfold H E
    ring
  have low : E (2*ℓ) (2*ℓ+2*r) x y z + ((2*ℓ-1)*x + 2*z) = 2*r + 2*2^e*z := by
    unfold E
    have hw : 2*ℓ-1+1 = 2*ℓ := by omega
    nlinarith only [congrArg (fun n => 2*ℓ*n) sum, congrArg (fun n => n*x) hw,
      congrArg (fun n => 2*n*z) hq, hr]
  have dv : 2^e ∣ (2*ℓ-1)*x + 2*z := by
    have eq : (2*ℓ-1)*x + 2*z + 2^e*(2*N) = 2^e*(H+2*z) := by
      linarith only [low, expansion]
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr ⟨_, eq⟩
  obtain ⟨rfl, rfl, rfl⟩ := lowUnique hl hp (by rw [hr, hq]) v dv
  refine ⟨a', i', j', u, ?_, ha, hi, hj⟩
  change H = 2*N
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^e from Nat.pow_pos (by decide))
  simp only [mul_zero, add_zero] at low
  linarith only [expansion, low]

end Spectra.Arith
