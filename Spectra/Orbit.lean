module

public import Spectra.Numbers
public import Spectra.Collision

/-! Descent along quadratic extensions and the action of Frobenius on the
descended multiplicative group. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF
variable {K : Type} [BF K]

theorem nested (x : K) (n t : Nat) : P (P x n) t = P x (n*t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ps, ih, Nat.mul_succ, pa]

theorem double (x : K) (n : Nat) : P x (n*2) = sq (P x n) := by rw [Nat.mul_two, pa]; rfl

def frob : Nat → Map K K
  | 0 => ⟨fun x => x, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun e => e⟩
  | n+1 =>
    let f : Map K K := frob n
    ⟨fun x => sq (f.f x), by rw [f.zero]; exact mz _, by rw [f.one, sq_one],
      fun x y => by rw [f.add, sq_add], fun x y => by rw [f.mul, sq_mul],
      fun e => f.inj (sq_inj e)⟩

theorem frobPower (e : Nat) (x : K) : (frob e).f x = P x (2^e) := by
  induction e with
  | zero => exact (p1 x).symm
  | succ e ih => change sq ((frob e).f x) = _; rw [ih, Nat.pow_succ, double]

theorem iterPower {H : Map K K} {h : Nat} (f : ∀ x, H.f x = P x h) (x : K) (i : Nat) :
    iter H x i = P x (h^i) := by
  induction i with
  | zero => exact (p1 _).symm
  | succ i ih => rw [step, f, ih, nested, Nat.pow_succ]

theorem chain (f : Map K K) (x : K) (i j : Nat) : iter f x (i+j) = iter f (iter f x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, step, ih]; rfl

theorem multiples {f : Map K K} {x : K} {i : Nat} (h : iter f x i = x) (n : Nat) :
    iter f x (i*n) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, chain, ih, h]

/-- On an odd cycle, doubling the step loses no fixed points. -/
theorem undoJump {f : Map K K} {x : K} {m : Nat} (odd : ∃ b, m=b+b+1)
    (p : iter f x m=x) (a i : Nat) (e : iter f x (2^a*i)=x) : iter f x i=x := by
  induction a with
  | zero => rw [Nat.pow_zero, Nat.one_mul] at e; exact e
  | succ a ih =>
    apply ih
    rw [Nat.pow_succ, Nat.mul_two, dist] at e
    have k := multiples p (2^a*i)
    obtain ⟨b,hb⟩ := odd
    rw [Nat.mul_comm m, hb, Nat.mul_succ, Nat.mul_add, ← dist, chain, multiples e b] at k
    exact k

/-- Cyclic presentation of the multiplicative subgroup of order N-1.
    Powers indexed by 1,...,N-1 give its distinct elements. -/
structure Generator (K : Type) [BF K] (N : Nat) where
  g : K
  nz : g ≠ 0
  cycle : P g N = g
  distinct : ∀ {i j : Nat}, 0 < i → i < N → 0 < j → j < N → P g i = P g j → i=j

namespace Generator

theorem normBound {a n : Nat} (h : a < n) : (n+1)*a < n*n := by
  rw [Nat.succ_mul]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (n*a))
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n h)

def norm {n : Nat} (u : Generator K (n*n)) : Generator K n where
  g := P u.g (n+1)
  nz := pnz u.nz _
  cycle := by rw [nested, Nat.succ_mul, pa, u.cycle, ps, mc]
  distinct := by
    intro i j hi li hj lj e
    rw [nested, nested] at e
    exact cancelM (Nat.zero_lt_succ n) (u.distinct (Nat.mul_pos (Nat.zero_lt_succ n) hi) (normBound li)
      (Nat.mul_pos (Nat.zero_lt_succ n) hj) (normBound lj) e)

def descend (n : Nat) : (a : Nat) → Generator K (n^(2^a)) → Generator K n
  | 0, u => (expOne n) ▸ u
  | a+1, u =>
    let e : n^(2^(a+1)) = n^(2^a)*n^(2^a) := by rw [Nat.pow_succ 2 a, Nat.mul_two, expAdd]
    descend n a (norm (e ▸ u))
end Generator

/-- H is h-Frobenius and s is its power with stride 2^a. The whole
    argument takes place inside K, including the descended generator. -/
structure Frame (K : Type) [BF K] (h m : Nat) extends Generator K (h^m) where
  H : Map K K
  s : Map K K
  a : Nat
  power : ∀ x, H.f x = P x h
  jump : ∀ x, s.f x = iter H x (2^a)
  big : 1 < h
  many : 2 < m
  odd : ∃ b, m=b+b+1

namespace Frame
variable {h m : Nat} (F : Frame K h m)
include F

theorem pos : 0 < m := Nat.zero_lt_of_lt F.many
theorem hpos : 0 < h := Nat.zero_lt_of_lt F.big
theorem card : 1 < h^m := expLt F.big F.pos

theorem ip (x : K) (i : Nat) : iter F.H x i = P x (h^i) := iterPower F.power x i

theorem multiple (x : K) (i : Nat) : iter F.s x i = iter F.H x (2^F.a*i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ih, F.jump, Nat.mul_succ, chain]

theorem mem : iter F.H F.g m = F.g := (F.ip _ _).trans F.cycle

theorem perm {x : K} (hx : iter F.H x m = x) : iter F.s x m = x := by
  rw [F.multiple, Nat.mul_comm]; exact multiples hx _

theorem comm (x : K) (t : Nat) : iter F.H (F.s.f x) t = F.s.f (iter F.H x t) := by
  rw [F.jump, F.jump, ← chain, ← chain, Nat.add_comm]

theorem commIter (x : K) (t i : Nat) : iter F.H (iter F.s x i) t = iter F.s (iter F.H x t) i := by
  rw [F.multiple, F.multiple, ← chain, ← chain, Nat.add_comm]

theorem commuteTrace (x : K) (t i : Nat) : iter F.H (tr F.s i x) t = tr F.s i (iter F.H x t) := by
  unfold tr; induction i with
  | zero =>
    rw [sz, sz]; exact iter_fixed F.H F.H.zero _
  | succ i ih => rw [ss, iter_add, ih, F.commIter]; rfl

theorem traceFixed {x : K} (hx : iter F.H x m = x) : F.H.f (tr F.s m x) = tr F.s m x := by
  have p : iter F.H (tr F.s m x) m = tr F.s m x := by rw [F.commuteTrace, hx]
  have r := tr_rotate F.s x m
  rw [F.perm hx] at r
  have k : F.s.f (tr F.s m x) = tr F.s m x := by
    have j := congrArg (fun u => u+x) r
    change F.s.f (tr F.s m x) + x + x = tr F.s m x + x + x at j
    rw [xa, xa] at j; exact j
  rw [F.jump] at k
  exact undoJump F.odd p F.a 1 (by rw [Nat.mul_one]; exact k)

theorem traceA {x : K} (hx : iter F.H x m = x) (h0 : x ≠ 0) :
    F.H.f (A F.s m x) = A F.s m x := by
  unfold A; rw [F.H.add, F.H.one, F.traceFixed]
  unfold rat; rw [iter_mul, F.comm, iter_inv _ h0, hx]

theorem traceB {x : K} (hx : iter F.H x m = x) : F.H.f (B F.s m x) = B F.s m x := by
  apply F.traceFixed; unfold cub sq; rw [iter_mul, iter_mul, F.comm, hx]

theorem memPow (i : Nat) : iter F.H (P F.g i) m = P F.g i := by rw [iter_pow, F.mem]

theorem primitiveOrbit {i : Nat} (hi : 0 < i) (li : i < m) : iter F.H F.g i ≠ F.g := by
  intro e
  rw [F.ip] at e
  exact Nat.ne_of_lt (expLt F.big hi) (F.distinct (Nat.pow_pos F.hpos) (expLt F.big li)
    Nat.zero_lt_one F.card (e.trans (p1 _).symm)).symm

theorem noReturn {i : Nat} (hi : 0 < i) (li : i < m) : iter F.s F.g i ≠ F.g := by
  intro e; rw [F.multiple] at e
  exact F.primitiveOrbit hi li (undoJump F.odd F.mem F.a i e)

theorem orbitDigit (i : Nat) : ∃ j, j < m ∧ iter F.H F.g i = P F.g (h^j) := by
  have zero : F.g = P F.g (h^0) := (p1 _).symm
  induction i with
  | zero => exact ⟨0, F.pos, zero⟩
  | succ i ih =>
    obtain ⟨j,hj,ej⟩ := ih
    have e : iter F.H F.g (i+1) = iter F.H F.g (j+1) := by
      rw [step, step, ej, F.ip]
    rcases Nat.lt_or_eq_of_le hj with a|b
    · exact ⟨j+1, a, e.trans (F.ip _ _)⟩
    · change j+1=m at b; rw [b, F.mem] at e
      exact ⟨0, F.pos, e.trans zero⟩

theorem digit (i : Nat) : ∃ j, j < m ∧ iter F.s F.g i = P F.g (h^j) := by
  rw [F.multiple]; exact F.orbitDigit _

theorem sqDigit (hh : h=2) (i : Nat) : ∃ j, j < m ∧ sq (iter F.s F.g i) = P F.g (h^j) := by
  have t (x : K) : sq x = F.H.f x := by rw [F.power, hh, p2]
  rw [t, F.multiple]; exact F.orbitDigit (2^F.a*i+1)

theorem degree (i : Nat) (hi : 0 < i) (li : i < m) :
    ∃ j, 0 < j ∧ j < m ∧ iter F.s F.g i = P F.g (h^j) := by
  obtain ⟨j,hj,e⟩ := F.digit i
  exact ⟨j, Nat.pos_of_ne_zero fun k => F.noReturn hi li (by rw [e, k, Nat.pow_zero, p1]), hj, e⟩

theorem digitMax {j : Nat} (hj : j < m) : h^j*h ≤ h^m := by
  rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right F.hpos hj
end Frame

/-- Build the orbit data by iterated relative quadratic norms. -/
def build {d a e m : Nat} (u : Generator K (2^(e*m))) (ed : e=d*2^a) (hd : 0 < d)
    (hm : 2 < m) (odd : ∃ b, m=b+b+1) : Frame K (2^d) m where
  toGenerator := Generator.descend ((2^d)^m) a ((show 2^(e*m) = ((2^d)^m)^(2^a) by
    rw [ed, assoc, Nat.mul_comm (2^a), ← assoc, expMul, expMul]) ▸ u)
  H := frob d
  s := frob e
  a := a
  power := frobPower d
  jump := by intro x; rw [frobPower, ed, expMul]; exact (iterPower (frobPower d) x _).symm
  big := expLt Nat.one_lt_two hd
  many := hm
  odd := odd

end Spectra.Short
