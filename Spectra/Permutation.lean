module

public import Spectra.Induction
public import Spectra.Divisor
import Mathlib.Tactic.Linarith

/-!
# From isolated powers to actual collisions

This argument works for every nontrivial divisor of q−1. It uses the
cyclic group of the full extension directly, with no subfield or cutoff.
-/

@[expose] public section

namespace Spectra
namespace Arith

variable {K : Type} [BF K] {d n ℓ r k b c : ℕ}

/-- Only the multiple 2N of the group order can occur, and its coefficient
is one. The Hermite power sum therefore detects a collision. -/
theorem Stage.collision (st : Stage ℓ r (d+d+1) k b c) (card : d+d+1+1 = 2^n)
    (hl : 2 < ℓ) (hr : 0 < r) (G : Cycle K d) :
    Nonempty (Collision (tri (2*ℓ) (2*ℓ+2*r) : K → K)) := by
  have bd := st.bound
  have kp : 0 < k := by
    have h := st.hit
    have s := (pack st.digits).1
    by_contra! neg
    rw [show b = 0 by omega, show c = 0 by omega, E, mul_zero, mul_zero] at h
    omega
  have kl : k ≤ d+d := by nlinarith
  refine ⟨hermitePair G card (by omega) (by omega) kp kl st.digits ?_ ?_⟩
  · rw [freqNat, st.hit, Nat.mul_comm 2, ← powProd, G.group.period, po]
  · intro a i j w h
    rw [freqNat] at h
    have lo := posE w (show 0 < 2*ℓ by omega) (show 0 < 2*ℓ+2*r by omega) kp
    have hi : E (2*ℓ) (2*ℓ+2*r) a i j < (d+d+1)*3 := by
      have eq := deficit (u := 2*ℓ) (w := 2*ℓ-1) (v := 2*ℓ+2*r)
        (r := r) (by omega) (by omega) (pack w).1
      omega
    obtain ⟨t, ht⟩ := periodDvd G 3 _ hi h
    have tl : t < 3 := Nat.lt_of_mul_lt_mul_left (ht ▸ hi)
    have tn : t ≠ 0 := by intro z; rw [z, mul_zero] at ht; omega
    have tOne : t ≠ 1 := by
      intro one
      rw [one, mul_one] at ht
      have bad := allOnes (u := 2*ℓ) (v := 2*ℓ+2*r)
        ⟨ℓ, by omega⟩ ⟨ℓ+r, by omega⟩ w n (by rw [ht, card])
      omega
    exact st.unique _ _ _ w (by rw [ht, show t = 2 by omega, Nat.mul_comm])

end Arith

theorem vCollision {K : Type} [BF K] {e m ℓ : ℕ}
    (L : Short.Presentation K e m) (he : 2 ≤ e) (hm : 1 < m)
    (hl : 1 < ℓ) (dvd : ℓ ∣ 2^e-1) :
    Nonempty (Collision (V e ℓ : K → K)) := by
  have four : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hq : 2^e-1+1 = 2^e := by omega
  obtain ⟨ρ, hr⟩ := dvd
  have hp : 0 < ρ := by
    by_contra! h
    rw [show ρ = 0 by omega, mul_zero] at hr
    omega
  have gt : 2 < ℓ := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e by omega)
    rw [hs, pow_add, pow_one] at hq
    by_contra! h
    rw [show ℓ = 2 by omega] at hr
    rw [hs, pow_add, pow_one] at hr four
    omega
  obtain ⟨N, k, b, c, hn, st⟩ := Arith.stages he gt hp hr.symm hq m hm
  obtain ⟨d, hd⟩ := Arith.binaryShape (show 0 < e*m from Nat.mul_pos (by omega) (by omega))
  rw [show N = d+d+1 by omega] at st
  unfold Short.Presentation at L
  rw [← hd] at L
  obtain ⟨pair⟩ := st.collision hd gt (by omega) (asCycle (d := d) L)
  rw [two_mul, two_mul] at pair
  exact ⟨vTransport hq hl pair⟩

end Spectra
