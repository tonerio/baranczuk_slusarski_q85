module

/-! Arithmetic of perfect fields in characteristic two. The recursive operations `P`
and `S` denote natural powers and sums over initial intervals, respectively. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra

/-- Computational interface of a perfect binary field. Inversion at zero is immaterial. -/
class BF (K : Type) extends Zero K, One K, Add K, Mul K, Inv K where
  eqD : DecidableEq K
  nontriv : (1 : K) ≠ 0
  az (x : K) : x + 0 = x
  ac (x y : K) : x + y = y + x
  aa (x y z : K) : x + y + z = x + (y + z)
  xx (x : K) : x + x = 0
  mz (x : K) : x * 0 = 0
  mo (x : K) : x * 1 = x
  mc (x y : K) : x * y = y * x
  ma (x y z : K) : x * y * z = x * (y * z)
  md (x y z : K) : x * (y + z) = x * y + x * z
  mi (x : K) : x ≠ 0 → x * x⁻¹ = 1
  root : K → K
  root_ok (x : K) : root x * root x = x

open BF
attribute [instance_reducible, instance] BF.eqD
variable {K : Type} [BF K]

theorem za (x : K) : 0 + x = x := by rw [ac, az]
theorem om (x : K) : 1 * x = x := by rw [mc, mo]
theorem zm (x : K) : 0 * x = 0 := by rw [mc, mz]
theorem dm (x y z : K) : (x + y) * z = x * z + y * z := by
  rw [mc, md, mc z x, mc z y]
theorem ml (x y z : K) : x * (y * z) = y * (x * z) := by
  rw [← ma, mc x y, ma]
theorem al (x y z : K) : x + (y + z) = y + (x + z) := by
  rw [← aa, ac x y, aa]
theorem a4 (x y z w : K) : x + y + (z + w) = x + z + (y + w) := by
  rw [aa, al y z, aa]
theorem m4 (x y z w : K) : x * y * (z * w) = x * z * (y * w) := by
  rw [ma, ml y z, ma]
theorem ax (x y : K) : x + (x + y) = y := by rw [← aa, xx, za]
theorem xa (x y : K) : x + y + y = x := by rw [aa, xx, az]
theorem sum_eq {x y : K} (h : x + y = 0) : x = y := by
  have e := congrArg (fun t => t + y) h
  change x + y + y = 0 + y at e
  rw [xa, za] at e; exact e
theorem nzsum {x y : K} (h : x ≠ y) : x + y ≠ 0 := fun e => h (sum_eq e)
theorem im {x : K} (hx : x ≠ 0) : x⁻¹ * x = 1 := by rw [mc, mi x hx]
theorem invnz {x : K} (hx : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro h; have e := mi x hx; rw [h, mz] at e; exact nontriv e.symm
theorem nzmul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h; have e := congrArg (fun t => x⁻¹ * t) h
  change x⁻¹ * (x * y) = x⁻¹ * 0 at e
  rw [← ma, im hx, om, mz] at e; exact hy e
theorem cancel {x y z : K} (hx : x ≠ 0) (e : x * y = x * z) : y = z := by
  have h := congrArg (fun t => x⁻¹ * t) e
  change x⁻¹ * (x * y) = x⁻¹ * (x * z) at h
  rw [← ma, im hx, om, ← ma, im hx, om] at h; exact h
theorem inv_unique {x y : K} (hx : x ≠ 0) (e : x * y = 1) : y = x⁻¹ :=
  cancel hx (e.trans (mi _ hx).symm)
theorem ii {x : K} (hx : x ≠ 0) : (x⁻¹)⁻¹ = x :=
  (inv_unique (invnz hx) (im hx)).symm
theorem inv_m {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : (x*y)⁻¹ = x⁻¹ * y⁻¹ := by
  symm; apply inv_unique (nzmul hx hy); rw [m4, mi x hx, mi y hy, mo]
theorem divback (x : K) {y : K} (hy : y ≠ 0) : x * y⁻¹ * y = x := by
  rw [ma, im hy, mo]
theorem divback' (x : K) {y : K} (hy : y ≠ 0) : x * y * y⁻¹ = x := by
  rw [ma, mi y hy, mo]

def sq (x : K) := x*x
theorem sq_add (x y : K) : sq (x+y) = sq x + sq y := by
  unfold sq; rw [dm, md, md, mc y x, ← aa, xa]
theorem sq_mul (x y : K) : sq (x*y) = sq x * sq y := m4 ..
theorem sq_one : sq (1 : K) = 1 := mo _
theorem sq_nz {x : K} (h : x ≠ 0) : sq x ≠ 0 := nzmul h h
theorem sq_inj {x y : K} (e : sq x = sq y) : x = y := by
  apply sum_eq
  have h : sq (x+y) = 0 := by rw [sq_add, e, xx]
  exact Decidable.byContradiction (fun hn => sq_nz hn h)

def P (x : K) : Nat → K
  | 0 => 1
  | n+1 => P x n * x

theorem pz (x : K) : P x 0 = 1 := rfl
theorem ps (x : K) (n : Nat) : P x (n+1) = P x n * x := rfl
theorem p1 (x : K) : P x 1 = x := om _
theorem p2 (x : K) : P x 2 = sq x := by rw [ps,p1]; rfl
theorem pnz {x : K} (h : x ≠ 0) (n : Nat) : P x n ≠ 0 := by
  induction n with
  | zero => exact nontriv
  | succ n ih => exact nzmul ih h
theorem pa (x : K) (i j : Nat) : P x (i+j) = P x i * P x j := by
  induction j with
  | zero => exact (mo _).symm
  | succ j ih => rw [Nat.add_succ, ps, ih, ps x j, ma]
theorem pm (x y : K) (n : Nat) : P (x*y) n = P x n * P y n := by
  induction n with
  | zero => exact (mo _).symm
  | succ n ih => rw [ps, ih, ps x n, ps y n, m4]
theorem pi {x : K} (hx : x ≠ 0) (n : Nat) : P (x⁻¹) n = (P x n)⁻¹ := by
  induction n with
  | zero => apply inv_unique nontriv; exact mo _
  | succ n ih => rw [ps, ih, ps x n, inv_m (pnz hx _) hx]
theorem po (n : Nat) : P (1 : K) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ps, ih, mo]

/-- Field embedding, used for the descent-to-extension step as well as σ itself. -/
structure Map (K L : Type) [BF K] [BF L] where
  f : K → L
  zero : f 0 = 0
  one : f 1 = 1
  add : ∀ x y, f (x+y) = f x + f y
  mul : ∀ x y, f (x*y) = f x * f y
  inj : ∀ {x y}, f x = f y → x = y

namespace Map
variable {L : Type} [BF L] (s : Map K L)
theorem nz {x : K} (h : x ≠ 0) : s.f x ≠ 0 := fun e => h (s.inj (e.trans s.zero.symm))
theorem inv {x : K} (h : x ≠ 0) : s.f (x⁻¹) = (s.f x)⁻¹ := by
  apply inv_unique (s.nz h); rw [← s.mul, mi x h, s.one]
theorem square (x : K) : s.f (sq x) = sq (s.f x) := s.mul ..
theorem pow (x : K) (n : Nat) : s.f (P x n) = P (s.f x) n := by
  induction n with
  | zero => exact s.one
  | succ n ih => rw [ps, s.mul, ih, ps]
end Map

/-- Sums over [0,n); without quotient types, function extensionality, or lists of proofs. -/
def S : Nat → (Nat → K) → K
  | 0, _ => 0
  | n+1, f => S n f + f n

theorem sz (f : Nat → K) : S 0 f = 0 := rfl
theorem ss (n : Nat) (f : Nat → K) : S (n+1) f = S n f + f n := rfl
theorem se (n : Nat) {f g : Nat → K} (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ss, ss, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self _)]
theorem s0 (n : Nat) {f : Nat → K} (h : ∀ i, i < n → f i = 0) : S n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ss, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self _), az]
theorem headOnly {n : Nat} {f : Nat → K} (h : ∀ i, i < n+1 → i ≠ 0 → f i = 0) : S (n+1) f = f 0 := by
  induction n with
  | zero => rw [ss, sz, za]
  | succ n ih => rw [ss, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h (n+1) (Nat.lt_succ_self _) (fun e => Nat.ne_of_lt (Nat.zero_lt_succ n) e.symm), az]
theorem sa (n : Nat) (f g : Nat → K) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => exact (az _).symm
  | succ n ih => rw [ss, ih, ss n f, ss n g, a4]
theorem sm (n : Nat) (x : K) (f : Nat → K) : S n (fun i => x * f i) = x * S n f := by
  induction n with
  | zero => exact (mz _).symm
  | succ n ih => rw [ss, ih, ss n f, md]
theorem ms (n : Nat) (x : K) (f : Nat → K) : S n (fun i => f i * x) = S n f * x := by
  induction n with
  | zero => exact (zm _).symm
  | succ n ih => rw [ss, ih, ss n f, dm]
theorem swap (n m : Nat) (f : Nat → Nat → K) :
    S n (fun i => S m (f i)) = S m (fun j => S n (fun i => f i j)) := by
  induction n with
  | zero => symm; exact s0 _ (fun _ _ => rfl)
  | succ n ih =>
    rw [ss, ih, ← sa]; apply se; intro j _; rfl
theorem oneSum (d : Nat) (a : K) : S (d+d+1) (fun _ => a) = a := by
  induction d with
  | zero => rw [ss, sz, za]
  | succ d ih => rw [Nat.succ_add, ss, ss, xa]; exact ih
end Spectra
