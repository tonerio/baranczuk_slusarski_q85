module

public import Spectra.Digits

/-! A positive exponent divisible by the group order must be at least twice
that order when the two nonlinear exponents are even and k is smaller than the order. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
namespace Arith
open BF

def E (u v a i j : Nat) := a+(u*i+v*j)

theorem posE {k a i j u v : Nat} (w : Split k a i j) (hu : 0<u) (hv : 0<v) (p : 0<k) : 0<E u v a i j := by
  have h1 : i ≤ u*i := by have t := Nat.mul_le_mul_right i hu; rw [Nat.one_mul] at t; exact t
  have h2 : j ≤ v*j := by have t := Nat.mul_le_mul_right j hv; rw [Nat.one_mul] at t; exact t
  exact Nat.lt_of_lt_of_le p (by rw [← (pack w).1]; exact Nat.add_le_add_left (Nat.add_le_add h1 h2) a)

theorem scale2 (u v i j : Nat) : u*(i+i)+v*(j+j) = (u*i+v*j)+(u*i+v*j) := by
  rw [Nat.mul_add,Nat.mul_add,line]

theorem bothEven {u v : Nat} (hu : ∃ t, u=t+t) (hv : ∃ t, v=t+t) (i j : Nat) :
    ∃ t, u*i+v*j=t+t := by
  obtain ⟨x,hx⟩ := hu; obtain ⟨y,hy⟩ := hv
  exact ⟨x*i+y*j,by rw [hx,hy,dist,dist,line]⟩

theorem notHead {u v : Nat} (hu : ∃ t, u=t+t) (hv : ∃ t, v=t+t) (a i j n : Nat) :
    E u v (a+a) i j + 1 ≠ 2^(n+1) := by
  obtain ⟨t,e⟩ := bothEven hu hv i j; unfold E; rw [e,line,powStep]; exact dbl_ne _ _

/-- j=1 in the Hermite sum forces k to contain every bit of 2^n−1. -/
theorem allOnes {u v k a i j : Nat} (hu : ∃ t, u=t+t) (hv : ∃ t, v=t+t) (w : Split k a i j)
    (n : Nat) (h : E u v a i j + 1 = 2^n) : 2^n ≤ k+1 := by
  induction n generalizing k a i j with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => cases w with
    | nil => exact False.elim (notHead hu hv 0 0 0 n h)
    | skip _ => exact False.elim (notHead hu hv _ _ _ n h)
    | mid _ => exact False.elim (notHead hu hv _ _ _ n h)
    | right _ => exact False.elim (notHead hu hv _ _ _ n h)
    | @left k a i j w =>
      unfold E at h; rw [scale2,lineL,powStep] at h
      have z : E u v a i j + 1 = 2^n := by
        apply dbl_inj; rw [Nat.succ_add]; exact h
      have le := ih w z
      have big := Nat.add_le_add le le; rw [Nat.succ_add] at big; rw [powStep]; exact big

theorem tilt {k a i j u v r w : Nat} (uu : u=w+1) (vv : v=u+(r+r)) (x : a+(i+j)=k) :
    E u v a i j + w*a = u*k+(r+r)*j := by
  unfold E; rw [vv,dist,← Nat.add_assoc (u*i),← Nat.mul_add,← Nat.add_assoc,
    Nat.add_assoc, Nat.add_comm ((r+r)*j), ← Nat.add_assoc, Nat.add_assoc a, Nat.add_comm (u*(i+j)),
    ← Nat.add_assoc a, Nat.add_comm a, ← Nat.succ_mul]
  change (w+1)*a + u*(i+j) + (r+r)*j = _
  rw [← uu,← Nat.mul_add,x]

theorem deficit {k a i j u v r w : Nat} (uu : u=w+1) (vv : v=u+(r+r)) (x : a+(i+j)=k) :
    E u v a i j + w*a + (r+r)*(a+i) = v*k := by
  have t : j+(a+i)=k := by rw [Nat.add_comm j,Nat.add_assoc,x]
  rw [tilt uu vv x,Nat.add_assoc,← Nat.mul_add,t,← dist,← vv]

variable {K : Type} [BF K]
theorem powProd (z : K) (u a : Nat) : P (P z u) a = P z (u*a) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [ps,ih,Nat.mul_succ,pa]
theorem freqNat (z : K) (u v a i j : Nat) : freq z (P z u) (P z v) 1 a i j = P z (E u v a i j) := by
  unfold freq E; rw [mo,powProd,powProd,pa,pa]

theorem periodDvd {d : Nat} (G : Cycle K d) (fuel x : Nat) (h : x < (d+d+1)*fuel) (e : P G.z x = 1) :
    (d+d+1) ∣ x := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero x h)
  | succ f ih =>
    cases Nat.lt_or_ge x (d+d+1) with
    | inl l => exact ⟨0,G.unique (Nat.le_of_lt_succ l) (Nat.zero_le _) e⟩
    | inr l =>
      obtain ⟨y,eq⟩ := gap l; rw [eq,pa,G.group.period,om] at e
      rw [eq,Nat.mul_succ,Nat.add_comm ((d+d+1)*f)] at h
      rw [eq]; exact vadd ⟨1,(Nat.mul_one _).symm⟩ (ih _ (Nat.lt_of_add_lt_add_left h) e)

end Arith
end Spectra
