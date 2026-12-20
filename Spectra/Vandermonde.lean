module

public import Spectra.Field

/-! An interpolation polynomial kills all frequencies except a designated
singleton. Its degree bounds the number of power sums needed to detect it. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF
variable {K : Type} [BF K]

/- An expression tree of frequencies, with multiplicities. No sorting,
   discrete logarithms, or distinctness test among the other leaves. -/
inductive Packet (K : Type) where
  | nil
  | atom (x : K)
  | join (l r : Packet K)

namespace Packet

def block (f : Nat → Packet K) : Nat → Packet K
  | 0 => nil
  | n+1 => join (block f n) (f n)

def weight : Packet K → Nat
  | nil => 0
  | atom _ => 1
  | join l r => l.weight + r.weight

def total (f : K → K) : Packet K → K
  | nil => 0
  | atom x => f x
  | join l r => l.total f + r.total f

def values (w : Packet K) (s : Nat) := w.total (fun y => P y s)

omit [BF K] in
theorem blockWeight {m n : Nat} (f : Nat → Packet K) (h : ∀ i, (f i).weight = m) :
    (block f n).weight = n*m := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => change (block f n).weight + (f n).weight = _; rw [ih, h, Nat.succ_mul]

theorem blockTotal (n : Nat) (w : K → K) (f : Nat → Packet K) :
    (block f n).total w = S n (fun i => (f i).total w) := by
  induction n with
  | zero => rfl
  | succ n ih => change (block f n).total w + (f n).total w = _; rw [ih]; rfl

theorem congrTotal (w : Packet K) {f g : K → K} (h : ∀ x, f x = g x) : w.total f = w.total g := by
  induction w with
  | nil => rfl
  | atom x => exact h x
  | join l r a b => change l.total f + r.total f = l.total g + r.total g; rw [a,b]

theorem linear (w : Packet K) (x : K) (f g : K → K) :
    w.total (fun y => f y + x * g y) = w.total f + x * w.total g := by
  induction w with
  | nil => change 0 = 0 + x * 0; rw [mz, az]
  | atom _ => rfl
  | join l r hl hr =>
    change l.total _ + r.total _ = (l.total f + r.total f) + x * (l.total g + r.total g)
    rw [hl, hr, md, a4]

inductive Absent (z : K) : Packet K → Prop where
  | nil : Absent z nil
  | atom {x} : x ≠ z → Absent z (.atom x)
  | join {l r} : Absent z l → Absent z r → Absent z (.join l r)

inductive Single (z : K) : Packet K → Prop where
  | atom {x} : x = z → Single z (.atom x)
  | left {l r} : Single z l → Absent z r → Single z (.join l r)
  | right {l r} : Absent z l → Single z r → Single z (.join l r)

omit [BF K] in
theorem noBlock {n : Nat} {z : K} {f : Nat → Packet K} (h : ∀ i, i < n → Absent z (f i)) :
    Absent z (block f n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .join (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

omit [BF K] in
theorem firstBlock {n : Nat} {z : K} {f : Nat → Packet K} (a : Single z (f 0))
    (h : ∀ i, i < n+1 → i ≠ 0 → Absent z (f i)) : Single z (block f (n+1)) := by
  induction n with
  | zero => exact .right .nil a
  | succ n ih =>
    exact .left (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h (n+1) (Nat.lt_succ_self _) (fun e => Nat.ne_of_lt (Nat.zero_lt_succ n) e.symm))

/- Applying each difference F(s+1) + x F(s) multiplies a frequency y by
   y+x. Skip a leaf equal to the protected frequency z. -/
def cost (z : K) : Packet K → Nat
  | nil => 0
  | atom x => if x = z then 0 else 1
  | join l r => l.cost z + r.cost z

def mask (z y : K) : Packet K → K
  | nil => 1
  | atom x => if x = z then 1 else y + x
  | join l r => l.mask z y * r.mask z y

theorem costLe (w : Packet K) (z : K) : w.cost z ≤ w.weight := by
  induction w with
  | nil => exact Nat.le_refl _
  | atom x =>
    change (if x = z then 0 else 1) ≤ 1
    by_cases a : x = z
    · rw [ite_eq_left a]; exact Nat.zero_le _
    · rw [ite_eq_right a]; exact Nat.le_refl _
  | join _ _ a b => exact Nat.add_le_add a b

theorem Single.short {w : Packet K} {z : K} (h : Single z w) : w.cost z < w.weight := by
  induction h with
  | @atom x e => change (if x = z then 0 else 1) < 1; rw [ite_eq_left e]; exact Nat.zero_lt_one
  | @left l r _ _ ih => exact Nat.add_lt_add_of_lt_of_le ih (costLe r z)
  | @right l r _ _ ih => exact Nat.add_lt_add_of_le_of_lt (costLe l z) ih

theorem protect (w : Packet K) (z : K) : w.mask z z ≠ 0 := by
  induction w with
  | nil => exact nontriv
  | atom x =>
    change (if x = z then 1 else z+x) ≠ 0
    by_cases h : x = z
    · rw [ite_eq_left h]; exact nontriv
    · rw [ite_eq_right h]; exact nzsum (fun e => h e.symm)
  | join _ _ a b => exact nzmul a b

theorem Absent.kill {w : Packet K} {z : K} (h : Absent z w) (f : K → K) :
    w.total (fun y => f y * w.mask z y) = 0 := by
  induction h generalizing f with
  | nil => rfl
  | @atom x hx => change f x * (if x = z then 1 else x+x) = 0; rw [ite_eq_right hx, xx, mz]
  | @join l r _ _ hl hr =>
    change l.total (fun y => f y * (l.mask z y * r.mask z y)) +
      r.total (fun y => f y * (l.mask z y * r.mask z y)) = 0
    rw [congrTotal l (g:= fun y => f y * r.mask z y * l.mask z y) (fun y => by rw [ma, mc (r.mask _ _)]),
        congrTotal r (g:= fun y => f y * l.mask z y * r.mask z y) (fun y => (ma ..).symm), hl, hr, az]

theorem Single.survive {w : Packet K} {z : K} (h : Single z w) (f : K → K) :
    w.total (fun y => f y * w.mask z y) = f z * w.mask z z := by
  induction h generalizing f with
  | @atom x e => cases e; rfl
  | @left l r _ hr ih =>
    change l.total (fun y => f y * (l.mask z y * r.mask z y)) +
      r.total (fun y => f y * (l.mask z y * r.mask z y)) = f z * (l.mask z z * r.mask z z)
    rw [congrTotal l (g:= fun y => f y * r.mask z y * l.mask z y) (fun y => by rw [ma, mc (r.mask _ _)]),
        congrTotal r (g:= fun y => f y * l.mask z y * r.mask z y) (fun y => (ma ..).symm), ih, hr.kill,
        az, ma, mc (r.mask z z)]
  | @right l r hl _ ih =>
    change l.total (fun y => f y * (l.mask z y * r.mask z y)) +
      r.total (fun y => f y * (l.mask z y * r.mask z y)) = f z * (l.mask z z * r.mask z z)
    rw [congrTotal l (g:= fun y => f y * r.mask z y * l.mask z y) (fun y => by rw [ma, mc (r.mask _ _)]),
        congrTotal r (g:= fun y => f y * l.mask z y * r.mask z y) (fun y => (ma ..).symm), hl.kill, ih, za, ma]

theorem applyMask (d w : Packet K) (z : K) (f : K → K) (n : Nat)
    (h : ∀ i, i ≤ n + d.cost z → w.total (fun y => f y * P y i) = 0) :
    ∀ i, i ≤ n → w.total (fun y => f y * d.mask z y * P y i) = 0 := by
  induction d generalizing f n with
  | nil =>
    intro i hi
    exact (congrTotal w (g:= fun y => f y * P y i) (fun y => by change f y * 1 * _ = _; rw [mo])).trans (h i hi)
  | atom x =>
    intro i hi
    by_cases a : x = z
    · have e (y : K) : (atom x).mask z y = 1 := ite_eq_left a
      rw [congrTotal w (g:= fun y => f y * P y i) (fun y => by rw [e, mo])]
      exact h i (Nat.le_trans hi (Nat.le_add_right _ _))
    · have e (y : K) : (atom x).mask z y = y + x := ite_eq_right a
      have c : (atom x).cost z = 1 := ite_eq_right a
      rw [c] at h
      have t (y : K) : f y * (atom x).mask z y * P y i = f y * P y (i+1) + x * (f y * P y i) := by
        rw [e, md, dm, ps, ma, ma, mc y, ml x]
      rw [congrTotal w t, linear, h (i+1) (Nat.succ_le_succ hi), h i (Nat.le_trans hi (Nat.le_succ _)), mz, az]
  | join l r hl hr =>
    intro i hi
    have a := hl f (n+r.cost z) (by
      intro j hj; apply h
      change j ≤ n + (l.cost z + r.cost z)
      rw [Nat.add_comm (l.cost z), ← Nat.add_assoc]; exact hj)
    have b := hr (fun y => f y * l.mask z y) n a i hi
    exact (congrTotal w (g:= fun y => f y * l.mask z y * r.mask z y * P y i)
      (fun y => by rw [ma (f y) (l.mask _ _)]; rfl)).trans b

theorem nonzero {z : K} {w : Packet K} (h : Single z w) : ¬ (∀ s, s < w.weight → values w s = 0) := by
  intro all
  have a := applyMask w w z (fun _ => 1) 0 (by
    intro i hi; rw [Nat.zero_add] at hi
    rw [congrTotal w (g:=fun y => P y i) (fun y => om _)]
    exact all i (Nat.lt_of_le_of_lt hi h.short)) 0 (Nat.le_refl _)
  rw [congrTotal w (f:=fun y => 1 * w.mask z y * P y 0) (g:=fun y => 1 * w.mask z y) (fun y => mo _), h.survive (fun _ => 1), om] at a
  exact protect w z a

/-- Bounded extraction with no choice operator. The executable checks small indices first. -/
def find (f : Nat → K) (base : Nat) : (n : Nat) →
    (¬ (∀ i, i < n → f (base+i) = 0)) → {i : Nat // i < n ∧ f (base+i) ≠ 0}
  | 0, h => False.elim (h fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  | n+1, h =>
    if e : f base = 0 then
      let a := find f (base+1) n (by
        intro all; apply h; intro i hi
        cases i with
        | zero => exact e
        | succ j => rw [Nat.add_succ, ← Nat.succ_add]; exact all j (Nat.lt_of_succ_lt_succ hi))
      ⟨a.val+1, Nat.succ_lt_succ a.property.1, by
        rw [Nat.add_succ, ← Nat.succ_add]; exact a.property.2⟩
    else ⟨0, Nat.zero_lt_succ _, e⟩

def sample {z : K} {w : Packet K} (h : Single z w) (f : Nat → K) (expansion : ∀ s, f s = values w s) :
    {s : Nat // s < w.weight ∧ f s ≠ 0} := by
  let a := find f 0 w.weight (by
    intro all; apply nonzero h; intro s hs; rw [← expansion, ← Nat.zero_add s]; exact all s hs)
  refine ⟨a.val, a.property.1, ?_⟩
  have e := a.property.2; rw [Nat.zero_add] at e; exact e

end Packet
end Spectra.Short
