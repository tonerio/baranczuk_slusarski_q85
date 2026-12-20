module

public import Spectra.Field

/-! Polarizing the sharp trinomial reduces a collision to a Frobenius difference.
For odd degree, the sum of the odd iterates inverts that difference on trace zero. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
open BF
variable {K : Type} [BF K]

structure Collision {L : Type} (f : L → L) where
  x : L
  y : L
  apart : x ≠ y
  same : f x = f y

def iter (s : Map K K) (x : K) : Nat → K
  | 0 => x
  | n+1 => s.f (iter s x n)

def tr (s : Map K K) (n : Nat) (x : K) := S n (iter s x)
def half (s : Map K K) (d : Nat) (x : K) := S d (fun i => iter s x (i+i+1))
def rat (s : Map K K) (r : K) := s.f r * r⁻¹
def cub (s : Map K K) (r : K) := r * sq (s.f r)
def A (s : Map K K) (n : Nat) (r : K) := 1 + tr s n (rat s r)
def B (s : Map K K) (n : Nat) (r : K) := tr s n (cub s r)
def defect (s : Map K K) (r : K) := 1 + sq (rat s r) + cub s r
def sharp (s : Map K K) (x : K) := x + sq (x * (s.f x + x))

variable (s : Map K K)
theorem baseFixed {x : K} (h : s.f x = x) : sharp s x = x := by
  unfold sharp sq; rw [h, xx, mz, mz, az]

theorem step (x : K) (n : Nat) : iter s x (n+1) = s.f (iter s x n) := rfl
theorem iter_nz {x : K} (h : x ≠ 0) (i : Nat) : iter s x i ≠ 0 := by
  induction i with
  | zero => exact h
  | succ i ih => exact s.nz ih
theorem iter_add (x y : K) (i : Nat) : iter s (x+y) i = iter s x i + iter s y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ih, s.add]; rfl
theorem iter_mul (x y : K) (i : Nat) : iter s (x*y) i = iter s x i * iter s y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ih, s.mul]; rfl
theorem iter_inv {x : K} (h : x ≠ 0) (i : Nat) : iter s (x⁻¹) i = (iter s x i)⁻¹ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ih, s.inv (iter_nz s h i)]; rfl
theorem iter_pow (x : K) (n i : Nat) : iter s (P x n) i = P (iter s x i) n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ih, s.pow]; rfl
theorem iter_comm (x : K) (i : Nat) : iter s (s.f x) i = s.f (iter s x i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ih]; rfl
theorem iter_rat {x : K} (h : x ≠ 0) (i : Nat) : iter s (rat s x) i = rat s (iter s x i) := by
  unfold rat; rw [iter_mul, iter_comm, iter_inv s h]
theorem iter_cub (x : K) (i : Nat) : iter s (cub s x) i = cub s (iter s x i) := by
  unfold cub sq; rw [iter_mul, iter_mul, iter_comm]
theorem iter_fixed {x : K} (h : s.f x = x) (i : Nat) : iter s x i = x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [step, ih, h]
theorem tr_add (n : Nat) (x y : K) : tr s n (x+y) = tr s n x + tr s n y := by
  unfold tr; rw [← sa]; exact se _ (fun i _ => iter_add s x y i)
theorem tr_scale (n : Nat) {a : K} (h : s.f a = a) (x : K) : tr s n (a*x) = a * tr s n x := by
  unfold tr; rw [← sm]; apply se; intro i _; rw [iter_mul, iter_fixed s h]
theorem tr_sq (n : Nat) (x : K) : tr s n (sq x) = sq (tr s n x) := by
  unfold tr; induction n with
  | zero => exact (mz _).symm
  | succ n ih => rw [ss, ih, ss n (iter s x), sq_add]; unfold sq; rw [iter_mul]
theorem tr_one (d : Nat) : tr s (d+d+1) 1 = 1 := by
  unfold tr
  exact (se _ (g := fun _ => 1) (fun i _ => iter_fixed s s.one i)).trans (oneSum d _)
theorem tr_rotate (x : K) (n : Nat) : s.f (tr s n x) + x = tr s n x + iter s x n := by
  unfold tr; induction n with
  | zero => rw [sz, s.zero]; rfl
  | succ n ih => rw [ss, s.add, ac _ x, ← aa, ac x, ih, step]
theorem tr_fixed {n : Nat} (cycle : ∀ x, iter s x n = x) (x : K) : s.f (tr s n x) = tr s n x := by
  have e := tr_rotate s x n; rw [cycle] at e
  have h := congrArg (fun y => y + x) e
  change s.f (tr s n x) + x + x = tr s n x + x + x at h
  rw [xa, xa] at h; exact h

/-- Fixed-length right inverse of σ+1 on the odd-degree trace kernel. -/
theorem half_identity (d : Nat) (x : K) :
    x + (s.f (half s d x) + half s d x) = tr s (d+d+1) x := by
  unfold half tr; induction d with
  | zero => rw [sz, s.zero, az, az, ss, sz, za]; rfl
  | succ d ih =>
    rw [ss d, s.add, a4, ← aa, ih, Nat.succ_add, ac (s.f _), ← aa]; rfl

theorem defect_tr (d : Nat) (r : K) :
    tr s (d+d+1) (defect s r) = sq (A s (d+d+1) r) + B s (d+d+1) r := by
  unfold defect A B; rw [tr_add, tr_add, tr_one, tr_sq, sq_add, sq_one]

/-- Polarization of x(σx+x) at the two points t·v and t·(v+1). -/
theorem polar (t v : K) :
    (t*v)*(s.f (t*v)+t*v) + (t*(v+1))*(s.f (t*(v+1))+t*(v+1)) =
    (t*s.f t)*(s.f v + v + 1) + sq t := by
  rw [md (t*v), md (t*(v+1)), a4, s.mul t v, s.mul t (v+1), s.add v 1, s.one]
  rw [m4 t v (s.f t) (s.f v), m4 t (v+1) (s.f t) (s.f v+1), ← md]
  change _ + (sq (t*v) + sq (t*(v+1))) = _
  rw [← sq_add, ← md, ax, mo, dm v 1, md v, mo, om, aa (v*s.f v) v, ax, ← aa v, ac v (s.f v)]

theorem rescale {r : K} (hr : r ≠ 0) :
    r⁻¹ * s.f (r⁻¹) * rat s r = sq (r⁻¹) := by
  unfold rat sq; rw [s.inv hr, ← ma, ma r⁻¹ _ (s.f r), im (s.nz hr), mo]
theorem undo {r : K} (hr : r ≠ 0) :
    sq (r⁻¹ * s.f (r⁻¹)) * cub s r = r⁻¹ := by
  unfold cub; rw [sq_mul, m4, ← sq_mul, s.inv hr, im (s.nz hr), sq_one, mo]
  unfold sq; rw [ma, im hr, mo]

theorem seam {r v : K} (hr : r ≠ 0) (h : sq (s.f v + v) = defect s r) :
    sharp s (r⁻¹*v) = sharp s (r⁻¹*(v+1)) := by
  apply sum_eq; unfold sharp
  rw [a4, ← md, ax, mo, ← sq_add, polar, ← rescale s hr, ← md, sq_mul,
    sq_add, sq_add, h, sq_one]
  have e : defect s r + 1 + sq (rat s r) = cub s r := by
    unfold defect; rw [aa _ 1, ac (1+sq _) (cub _ _), xa]
  rw [e, undo s hr, xx]

def fromSeam (r v : K) (hr : r ≠ 0) (h : sq (s.f v + v) = defect s r) : Collision (sharp s) where
  x := r⁻¹ * v
  y := r⁻¹ * (v+1)
  apart := by
    intro e; have w := cancel (invnz hr) e
    have h' : v + v = v + (v+1) := congrArg (fun t => v + t) w
    rw [xx, ax] at h'; exact nontriv h'.symm
  same := seam s hr h

def oddPair (d : Nat) (r : K) (hr : r ≠ 0) (h : sq (A s (d+d+1) r) = B s (d+d+1) r) :
    Collision (sharp s) := by
  let u := half s d (defect s r)
  have hz := half_identity s d (defect s r)
  rw [defect_tr, h, xx] at hz
  have hu : s.f u + u = defect s r := (sum_eq hz).symm
  apply fromSeam s r (root u) hr
  have e : sq (root u) = u := root_ok u
  rw [sq_add, ← s.square, e, hu]

/-- A non-fixed element on a two-cycle suffices for every even degree. -/
def evenPair (w : K) (h : s.f w ≠ w) (e : s.f (s.f w) = w) : Collision (sharp s) := by
  let t := s.f w + w
  have ht : t ≠ 0 := nzsum h
  have st : s.f t = t := by unfold t; rw [s.add, e, ac]
  apply fromSeam s 1 (w * t⁻¹) nontriv
  rw [s.mul, s.inv ht, st, ← dm]
  change sq (t * t⁻¹) = defect s 1
  unfold defect rat cub; rw [mi t ht, s.one, mi _ nontriv, sq_one, om, xx, za]

end Spectra
