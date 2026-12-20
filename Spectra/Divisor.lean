module

public import Spectra.Spectrum

/-! The polynomial in equation (9), with an arbitrary exponent parameter,
and its expansion as a trinomial. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
open BF
open Short (Listing Presentation)

namespace Arith

theorem binaryShape {e : Nat} (p : 0<e) : ∃ d, d+d+1+1 = 2^e := by
  cases e with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ e =>
    have v : 1≤2^e := Nat.pow_pos (by decide)
    obtain ⟨d,h⟩ := gap v
    refine ⟨d,?_⟩; rw [powStep,h,Nat.add_comm 1 d,Nat.succ_add d (d+1)]; rfl

end Arith

variable {K : Type} [BF K]

def V (e l : Nat) (x : K) := x + sq (P x (l-1) * (P x (2^e) + x))

theorem vEq {e r l : Nat} (base : r+1=2^e) (hl : 1<l) (x : K) :
    V e l x = tri (l+l) (l+l+(r+r)) x := by
  have sl := (Short.subOne hl).2
  have n : (l-1)+(r+1) = l+r := by rw [Nat.add_comm r,← Nat.add_assoc,sl]
  unfold V tri
  rw [← base,md,← pa,← ps,n,sl,sq_add,Arith.line,pa x l l,pa x (l+r) (l+r),ac (sq _),aa]
  rfl

def vTransport {e l r : Nat} (base : r+1=2^e) (hl : 1<l)
    (p : Collision (tri (l+l) (l+l+(r+r)) : K → K)) : Collision (V e l : K → K) :=
  ⟨p.x,p.y,p.apart,(vEq base hl p.x).trans (p.same.trans (vEq base hl p.y).symm)⟩

end Spectra
