module

public import Spectra.Blocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One surviving exponent in every extension

With r = q−1 and N = q^m−1 we construct a power k for which the maximum
exponent is at most 3N−r. The binary expansion has exactly one term of
exponent 2N. A separate low-bit argument rules out exponent N.
-/

@[expose] public section

namespace Spectra.Arith

structure Stage (ℓ r N k b c : ℕ) : Prop where
  digits : Split k 0 b c
  hit : E (2*ℓ) (2*ℓ+2*r) 0 b c = 2*N
  bound : (2*ℓ+2*r)*k + r ≤ 3*N
  unique : ∀ a i j, Split k a i j → E (2*ℓ) (2*ℓ+2*r) a i j = 2*N →
    a = 0 ∧ i = b ∧ j = c

variable {e ℓ r ρ N k b c : ℕ}

/-- In the first block, ℓ divides a and a is at most b < ℓ. -/
theorem initial (hl : 2 < ℓ) (hp : 0 < ρ) (hr : ℓ*ρ = r)
    (dig : Split k 0 b c) (small : b < ℓ)
    (hit : E (2*ℓ) (2*ℓ+2*r) 0 b c = 2*N)
    (bound : (2*ℓ+2*r)*k + r ≤ 3*N) : Stage ℓ r N k b c := by
  refine ⟨dig, hit, bound, ?_⟩
  intro a i j w hw
  have s := (pack w).1
  have t := (pack dig).1
  have rp : 0 < r := by nlinarith
  have h : E (2*ℓ) (2*ℓ+2*r) a i j = E (2*ℓ) (2*ℓ+2*r) 0 b c := hw.trans hit.symm
  have dv : ℓ ∣ a := by
    have dl : ℓ ∣ 2*ℓ := dvd_mul_left _ _
    have dr : ℓ ∣ 2*ℓ+2*r := Nat.dvd_add dl (dvd_mul_of_dvd_right ⟨ρ, hr.symm⟩ _)
    have rest (i j : ℕ) : ℓ ∣ 2*ℓ*i + (2*ℓ+2*r)*j :=
      Nat.dvd_add (dvd_mul_of_dvd_left dl _) (dvd_mul_of_dvd_left dr _)
    apply (Nat.dvd_add_iff_left (rest i j)).mpr
    change ℓ ∣ E _ _ a i j
    rw [h, E, zero_add]
    exact rest _ _
  unfold E at h
  have le : a ≤ b := by
    by_contra! bad
    have hj : j < c := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_left hj rp, congrArg (fun n => 2*ℓ*n) s,
      congrArg (fun n => 2*ℓ*n) t]
  have az : a = 0 := Nat.eq_zero_of_dvd_of_lt dv (by omega)
  subst a
  have je : j = c := by
    apply Nat.eq_of_mul_eq_mul_left rp
    nlinarith only [h, congrArg (fun n => 2*ℓ*n) s, congrArg (fun n => 2*ℓ*n) t]
  exact ⟨rfl, by omega, je⟩

theorem powerRight (d : ℕ) : Split (2^d) 0 0 (2^d) := by
  induction d with
  | zero => exact .right .nil
  | succ d ih => rw [powStep]; exact .skip ih

/-- For m = 2 take k = q−1 if ρ > 1. If ℓ = q−1, use the shorter
k = 1 + q/2 so the maximum exponent still stays below 3N. -/
theorem quadratic (he : 2 ≤ e) (hl : 2 < ℓ) (hp : 0 < ρ) (hr : ℓ*ρ = r)
    (hq : r+1 = 2^e) :
    ∃ k b c, Stage ℓ r (r*(r+2)) k b c := by
  by_cases h : ρ = 1
  · subst ρ
    rw [mul_one] at hr
    subst r
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he
    rw [hd, pow_add] at hq
    let u := 2^d
    have ht : ℓ+1 = 4*u := hq
    refine ⟨_, _, _, initial hl (by decide : 0 < 1) (mul_one ℓ) (.mid (powerRight d))
      (by omega) ?_ ?_⟩
    · unfold E
      change 0 + (2*ℓ*1 + (2*ℓ+2*ℓ)*(u+u)) = _
      nlinarith
    · change (2*ℓ+2*ℓ)*(u+u+1)+ℓ ≤ _
      nlinarith
  · obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 2 ≤ ℓ by omega)
    have le : 2*ℓ ≤ r := by nlinarith [show 2 ≤ ρ by omega]
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show x ≤ r by omega)
    have dig := complementary (x := x) (y := y) (e := e) (by omega)
    rw [← hy] at dig
    refine ⟨_, _, _, initial hl hp hr dig (by omega) ?_ ?_⟩
    · unfold E
      nlinarith [congrArg (fun n => 2*ℓ*n) hy, congrArg (fun n => 2*r*n) hy,
        congrArg (fun n => 2*r*n) hx]
    · nlinarith [Nat.mul_le_mul_right r le]

/-- Attach ρ in the low e bits. The slack r in the degree bound is
preserved since 2ρ ≤ q. -/
theorem Stage.step (st : Stage ℓ r N k b c) (hl : 2 < ℓ) (hp : 0 < ρ)
    (hr : ℓ*ρ = r) (hq : r+1 = 2^e) :
    Stage ℓ r (2^e*N+r) (2^e*k+ρ) (2^e*b+ρ) (2^e*c) := by
  have pl : 2*ρ < 2^e := by nlinarith
  refine ⟨padBlock st.digits (by omega), ?_, ?_, ?_⟩
  · have eq := st.hit
    unfold E at eq ⊢
    linarith only [congrArg (fun n => 2^e*n) eq, hr]
  · linarith only [Nat.mul_le_mul_left (2^e) st.bound, Nat.mul_le_mul_left r pl.le, hr]
  · intro a i j w h
    obtain ⟨a', i', j', u, h', ha, hi, hj⟩ := peel hl hp hr hq w h
    obtain ⟨rfl, rfl, rfl⟩ := st.unique _ _ _ u h'
    exact ⟨ha, hi, hj⟩

theorem stages (he : 2 ≤ e) (hl : 2 < ℓ) (hp : 0 < ρ)
    (hr : ℓ*ρ = r) (hq : r+1 = 2^e) (m : ℕ) (hm : 2 ≤ m) :
    ∃ N k b c, N+1 = 2^(e*m) ∧ Stage ℓ r N k b c := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨k, b, c, st⟩ := quadratic he hl hp hr hq
    refine ⟨_, k, b, c, ?_, st⟩
    rw [pow_mul, ← hq]
    ring
  | succ m _ ih =>
    obtain ⟨N, k, b, c, hn, st⟩ := ih
    refine ⟨_, _, _, _, ?_, st.step hl hp hr hq⟩
    rw [Nat.mul_succ, pow_add, ← hn]
    nlinarith

end Spectra.Arith
