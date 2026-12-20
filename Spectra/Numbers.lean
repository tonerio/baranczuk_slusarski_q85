module

/-! Factoring out powers of two from the base exponent and inverting cubing
over a field with odd binary exponent. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short

theorem dist (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem assoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem mulSwap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

theorem expAdd (x a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih => rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ x b, assoc]

theorem expMul (x a b : Nat) : x^(a*b) = (x^a)^b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, expAdd, ih, Nat.pow_succ]

theorem expOne (x : Nat) : x^1 = x := Nat.one_mul _

theorem expStep {x : Nat} (hx : 1 < x) (a : Nat) : x^a < x^(a+1) := by
  rw [Nat.pow_succ]
  have h := Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (n:=a) (Nat.zero_lt_of_lt hx))
  rw [Nat.mul_one] at h; exact h

theorem expLt {x a b : Nat} (hx : 1 < x) (h : a < b) : x^a < x^b :=
  Nat.lt_of_lt_of_le (expStep hx a) (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hx) h)

theorem gap {x a b : Nat} (hx : 1 < x) (h : x^a < x^b) : x^a * x ≤ x^b := by
  have h' : a < b := Nat.lt_of_not_ge fun e => Nat.not_le_of_gt h (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hx) e)
  rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hx) h'

theorem cancelN {a b c : Nat} (h : a+c = b+c) : a = b := by
  rcases Nat.lt_trichotomy a b with l|e|r
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_right l c) h)
  · exact e
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_right r c) h.symm)

theorem cancelM {a b c : Nat} (hc : 0 < c) (h : c*a = c*b) : a = b := by
  rcases Nat.lt_trichotomy a b with l|e|r
  · exact False.elim (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left l hc) h)
  · exact e
  · exact False.elim (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left r hc) h.symm)

theorem lowDigit {h a b c d : Nat} (hc : c < h) (hd : d < h) (e : h*a+c = h*b+d) : c = d := by
  have lt {u v w y : Nat} (hw : w < h) (h0 : u < v) : h*u+w < h*v+y := by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw (h*u))
    rw [← Nat.mul_succ]; exact Nat.le_trans (Nat.mul_le_mul_left h h0) (Nat.le_add_right _ _)
  rcases Nat.lt_trichotomy a b with l|eq|r
  · exact False.elim (Nat.ne_of_lt (lt hc l) e)
  · rw [eq, Nat.add_comm (h*b), Nat.add_comm (h*b)] at e; exact cancelN e
  · exact False.elim (Nat.ne_of_lt (lt hd r) e.symm)

def halve : (n : Nat) → Sum {k : Nat // n = k+k} {k : Nat // n = k+k+1}
  | 0 => .inl ⟨0, rfl⟩
  | n+1 => match halve n with
    | .inl k => .inr ⟨k.val, congrArg Nat.succ k.property⟩
    | .inr k => .inl ⟨k.val+1, (congrArg Nat.succ k.property).trans (by rw [Nat.succ_add]; rfl)⟩

structure Parts (e : Nat) where
  b : Nat
  a : Nat
  ok : e = (b+b+1)*2^a

/-- Total factoring by two; fuel is bounded by the original input. -/
def factorAux : (fuel e : Nat) → e ≤ fuel → 0 < e → Parts e
  | 0, _, he, hp => False.elim (Nat.not_le_of_gt hp he)
  | n+1, e, he, hp => match halve e with
    | .inr k => ⟨k.val, 0, by rw [Nat.pow_zero, Nat.mul_one]; exact k.property⟩
    | .inl k =>
      have hk : 0 < k.val := Nat.pos_of_ne_zero (fun h => by rw [k.property, h] at hp; exact Nat.not_lt_zero _ hp)
      have hl : k.val < e := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) (Nat.le_of_eq k.property.symm)
      let p := factorAux n k.val (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hl he)) hk
      ⟨p.b, p.a+1, k.property.trans (by rw [Nat.pow_succ, ← assoc, Nat.mul_two, ← p.ok])⟩

def factor (e : Nat) (he : 0 < e) : Parts e := factorAux e e (Nat.le_refl _) he

/-- Inverse of cubing on the group of order 2^(2b+1)-1. -/
def cubeIndex : Nat → Nat
  | 0 => 1
  | b+1 => 4 * cubeIndex b + 1

theorem cubeIndexOk (b : Nat) : 3*cubeIndex b + 1 = 2*2^(b+b+1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change 3*(4*cubeIndex b + 1)+1 = _
    rw [Nat.mul_add, mulSwap 3 4, Nat.add_assoc]
    change 4*(3*cubeIndex b) + 4*1 = _
    rw [← Nat.mul_add, ih, Nat.succ_add, mulSwap 4 2, Nat.mul_comm 4]
    change 2*(2^(b+b+1)*4) = 2*2^(b+b+1+2)
    rw [expAdd 2 (b+b+1) 2]

end Spectra.Short
