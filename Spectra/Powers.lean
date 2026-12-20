module

public import Spectra.Collision

/-! Power sums on a cyclic group and elementary uniqueness of binary digits. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
open BF
variable {K : Type} [BF K]

structure UnitAt (N : Nat) (x : K) : Prop where
  nz : x ≠ 0
  period : P x N = 1

namespace UnitAt
variable {N : Nat} {x y : K}
theorem one : UnitAt N (1 : K) := ⟨nontriv, po _⟩
theorem mul (h : UnitAt N x) (k : UnitAt N y) : UnitAt N (x*y) := by
  refine ⟨nzmul h.nz k.nz, ?_⟩; rw [pm, h.period, k.period, mo]
end UnitAt

theorem geom (x : K) (n : Nat) : (1+x) * S n (P x) = 1 + P x n := by
  induction n with
  | zero => rw [sz, mz, pz, xx]
  | succ n ih => rw [ss, md, ih, dm, om, mc x, ← aa, xa, ps]

/-- Elementary digit uniqueness. -/
theorem lowLT {a b d e k : Nat} (h : a < b) (l : d < k) : k*a+d < k*b+e := by
  have t := Nat.mul_le_mul_left k h
  rw [Nat.mul_succ] at t
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l _) (Nat.le_trans t (Nat.le_add_right _ _))

theorem lowEq {a b d e k : Nat} (l : d < k) (r : e < k) (h : k*a+d = k*b+e) : d=e := by
  cases Nat.lt_trichotomy a b with
  | inl lt => exact False.elim (Nat.ne_of_lt (lowLT lt l) h)
  | inr hx => cases hx with
    | inr gt => exact False.elim (Nat.ne_of_lt (lowLT gt r) h.symm)
    | inl eq =>
      rw [eq] at h
      cases Nat.lt_trichotomy d e with
      | inl lt => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left lt _) h)
      | inr hx => cases hx with
        | inl he => exact he
        | inr gt => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left gt _) h.symm)

def Unique (b : K) (M : Nat) := ∀ {i j : Nat}, i ≤ M → j ≤ M → P b i = P b j → i = j

theorem noParity {a b : Nat} (u : ∃ j, a = 2*j) (v : ∃ j, b = 2*j) : a+1 ≠ b := by
  obtain ⟨j,rfl⟩ := u; obtain ⟨k,rfl⟩ := v
  intro h; have bad : (1:Nat) = 0 := lowEq (k:=2) (a:=j) (b:=k) (by decide) (by decide) h
  exact (by decide : (1:Nat) ≠ 0) bad

end Spectra
