module

public import Spectra.Search

/-! From a trace witness to two distinct points with equal images under the
sharp trinomial. Here `P` denotes powering and `polynomial` denotes the trinomial. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF
variable {K : Type} [BF K] {e m : Nat}

def trace (e m : Nat) (x : K) := S m (fun i => P x ((2^e)^i))
def traceA (e m : Nat) (r : K) := 1 + trace e m (P r (2*2^e - 2))
def traceB (e m : Nat) (r : K) := trace e m (P r (2*2^e + 1))
def polynomial (e : Nat) (x : K) := x + sq (x * (P x (2^e) + x))

theorem traceFormula (e m : Nat) (x : K) : trace e m x = tr (frob e) m x := by
  exact se m fun i _ => (iterPower (frobPower e) x i).symm

theorem squareRatio (q : Nat) (hq : 0 < q) {r : K} (hr : r ≠ 0) :
    P r (2*q - 2) = sq (P r q * r⁻¹) := by
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero 0 hq)
  | succ q =>
    rw [Nat.mul_succ, Nat.succ_sub_succ, Nat.succ_sub_succ, Nat.sub_zero, Nat.mul_comm 2,
        double, ps, divback' _ hr]

theorem formulaA {r : K} (hr : r ≠ 0) : traceA e m r = sq (A (frob e) m r) := by
  unfold traceA A rat
  rw [traceFormula, squareRatio _ (Nat.pow_pos (by decide)) hr, tr_sq, frobPower, sq_add, sq_one]

theorem formulaB (r : K) : traceB e m r = B (frob e) m r := by
  unfold traceB B cub; rw [traceFormula, ps, Nat.mul_comm 2, double, mc, frobPower]

theorem polynomialFormula (e : Nat) (x : K) : polynomial e x = sharp (frob e) x := by
  unfold polynomial sharp; rw [frobPower]

structure Witness (K : Type) [BF K] (e m : Nat) where
  r : K
  nz : r ≠ 0
  equality : traceA e m r = traceB e m r

/-- Recover the same nonzero denominator from a short power search. -/
def witnessOfHit {g : K} {n : Nat} (hg : g ≠ 0) (hit : Hit (frob e) m g n) : Witness K e m := by
  have hx := nzmul hit.nonzero (pnz hg hit.i)
  exact ⟨_, hx, (formulaA hx).trans (hit.valid.trans (formulaB _).symm)⟩

/-- No bound or parity restriction on a; d=2b+1 is odd. -/
def solveParts {e n : Nat} (u : Generator K (2^(e*(n+1)))) (b a : Nat) (ed : e = (b+b+1)*2^a)
    (hm : 2 < n+1) (odd : ∃ j, n+1 = j+j+1) : Witness K e (n+1) := by
  cases b with
  | zero =>
    let G : Frame K 2 (n+1) := build u ed Nat.zero_lt_one hm odd
    exact witnessOfHit G.nz G.binary
  | succ b =>
    let G := build u ed (Nat.zero_lt_succ _) hm odd
    have three : 2 < b+1+(b+1)+1 := Nat.succ_lt_succ (Nat.add_le_add (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
    exact witnessOfHit G.nz (G.large (expLt Nat.one_lt_two three) (b+1) rfl)

/-- Any positive e (in particular every positive even e) and every odd m ≥ 3.
    A single primitive element of K suffices. No subfield generator is an input. -/
def solveGenerator (u : Generator K (2^(e*m))) (he : 0 < e) (hm : 2 < m)
    (odd : ∃ j, m=j+j+1) : Witness K e m := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ hm)
  | succ n =>
    let p := factor e he
    exact solveParts u p.b p.a p.ok hm odd

def halfIndex (m : Nat) (odd : ∃ j, m=j+j+1) : {j : Nat // m=j+j+1} :=
  match halve m with
  | .inr j => j
  | .inl j => False.elim (by
    obtain ⟨k,hk⟩ := odd
    exact Binary.mismatch (u:=j.val) (v:=k) (by rw [Nat.two_mul, Nat.two_mul]; exact j.property.symm.trans hk))

/-- Construct two distinct elements with the same polynomial value. -/
def Witness.pair (w : Witness K e m) (odd : ∃ j, m=j+j+1) : Collision (polynomial e (K:=K)) := by
  have eq : sq (A (frob e) m w.r) = B (frob e) m w.r :=
    (formulaA w.nz).symm.trans (w.equality.trans (formulaB _))
  let j := halfIndex m odd
  have v : sq (A (frob e) (j.val+j.val+1) w.r) = B (frob e) (j.val+j.val+1) w.r := by
    rw [← j.property]; exact eq
  let c := oddPair (frob e) j.val w.r w.nz v
  exact ⟨c.x,c.y,c.apart,(polynomialFormula e _).trans (c.same.trans (polynomialFormula e _).symm)⟩

def collisionGenerator (u : Generator K (2^(e*m))) (he : 0 < e) (hm : 2 < m)
    (odd : ∃ j, m=j+j+1) : Collision (polynomial e (K:=K)) :=
  (solveGenerator u he hm odd).pair odd

end Spectra.Short
