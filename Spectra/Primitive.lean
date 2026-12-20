module

public import Spectra.Finite

/-! Construction of a primitive element from a listing of the nonzero elements. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF
variable {K : Type} [BF K] {r n t : Nat}

theorem diff {i j : Nat} (h : i ≤ j) : ∃ k, j=i+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k+1,congrArg Nat.succ hk⟩

theorem quotientPos {a b d : Nat} (hd : 0 < d) (e : a*b=d) : 0 < b := by
  apply Nat.pos_of_ne_zero; intro eq; rw [← e, eq, Nat.mul_zero] at hd; exact Nat.not_lt_zero _ hd

theorem quotientLt {a b d : Nat} (hd : 0 < d) (ha : 1 < a) (e : a*b=d) : b < d := by
  have z := Nat.mul_lt_mul_of_pos_right ha (quotientPos hd e)
  rw [Nat.one_mul, e] at z; exact z

def trial (p r : Nat) : Nat :=
  match least (fun i => p*i=r) (fun _ => inferInstance) (r+1) with
  | .inl _ => 0
  | .inr i => i.val

theorem trialOk {p k : Nat} (hp : 0 < p) (e : p*k=r) : p*trial p r = r := by
  unfold trial
  cases least (fun i => p*i=r) (fun _ => inferInstance) (r+1) with
  | inl no =>
    have h := Nat.mul_le_mul_right k hp
    change 1*k ≤ p*k at h; rw [Nat.one_mul, e] at h
    exact False.elim (no k (Nat.lt_succ_of_le h) e)
  | inr i => exact i.property.2.1

structure Factor (r : Nat) where
  p : Nat
  k : Nat
  large : 1 < p
  pos : 0 < k
  small : k < r
  eqn : p*k = r
  prime : ∀ i j, 1 < i → i < p → i*j ≠ p

def splitPrime (r : Nat) (hr : 1 < r) : Factor r :=
  match least (fun p => 1 < p ∧ p*trial p r=r) (fun _ => inferInstance) (r+1) with
  | .inl no => False.elim (no r (Nat.lt_succ_self _) ⟨hr, trialOk (Nat.zero_lt_of_lt hr) (Nat.mul_one r)⟩)
  | .inr z =>
    have hp := z.property.2.1.1
    have e := z.property.2.1.2
    ⟨z.val, trial z.val r, hp, quotientPos (Nat.zero_lt_of_lt hr) e, quotientLt (Nat.zero_lt_of_lt hr) hp e, e,
     by
       intro i j hi li hij; apply z.property.2.2 i li
       exact ⟨hi, trialOk (k:=j*trial z.val r) (Nat.zero_lt_of_lt hi) (by rw [← assoc, hij, e])⟩⟩

structure Exact (x : K) (r : Nat) : Prop where
  pos : 0 < r
  period : P x r = 1
  first : ∀ i, 0 < i → i < r → P x i ≠ 1

namespace Exact
variable {x : K}

theorem divides (u : Exact x r) (e : P x n=1) : ∃ k, r*k=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · exact ⟨0,z.symm⟩
    rcases Nat.lt_or_ge n r with l|ge
    · exact False.elim (u.first n (Nat.pos_of_ne_zero z) l e)
    obtain ⟨i,hi⟩ := diff ge
    have li : i<n := by rw [hi, Nat.add_comm]; exact Nat.lt_add_of_pos_right u.pos
    rw [hi, pa, u.period, om] at e
    obtain ⟨k,hk⟩ := ih i li e
    exact ⟨k+1, by rw [Nat.mul_succ, hk, Nat.add_comm, ← hi]⟩

theorem distinct (u : Exact x r) (hx : x ≠ 0) {i j : Nat} (pi : 0<i) (li : i<r+1)
    (pj : 0<j) (lj : j<r+1) (e : P x i=P x j) : i=j := by
  have no {a b : Nat} (pa' : 0<a) (lb : b<r+1) (l : a<b) (eq : P x a=P x b) : False := by
    obtain ⟨d,hd⟩ := diff (Nat.le_of_lt l)
    have pd : 0 < d := Nat.pos_of_ne_zero fun z => Nat.ne_of_lt l (by rw [hd,z,Nat.add_zero])
    have ld : d<b := by rw [hd, Nat.add_comm]; exact Nat.lt_add_of_pos_right pa'
    apply u.first d pd (Nat.lt_of_lt_of_le ld (Nat.le_of_lt_succ lb))
    rw [hd, pa] at eq
    exact cancel (pnz hx _) (eq.symm.trans (mo _).symm)
  rcases Nat.lt_trichotomy i j with l|same|g
  · exact False.elim (no pi lj l e)
  · exact same
  · exact False.elim (no pj li g e.symm)
end Exact

namespace Factor
variable (f : Factor r) {x : K}

theorem orderPrime (hn : x ≠ 1) (hp : P x f.p=1) : Exact x f.p := by
  cases least (fun i => 0<i ∧ P x i=1) (fun _ => inferInstance) (f.p+1) with
  | inl no => exact False.elim (no _ (Nat.lt_succ_self _) ⟨Nat.zero_lt_of_lt f.large, hp⟩)
  | inr z =>
    have u : Exact x z.val := ⟨z.property.2.1.1, z.property.2.1.2,
      fun i hi li e => z.property.2.2 i li ⟨hi,e⟩⟩
    have h : 1 < z.val := Nat.lt_of_le_of_ne u.pos (by
      intro e; have a := u.period; rw [← e,p1] at a; exact hn a)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ z.property.1) with l|eq
    · obtain ⟨k,hk⟩ := u.divides hp; exact False.elim (f.prime _ _ h l hk)
    · exact eq ▸ u

theorem raiseOrder (u : Exact (P x f.p) f.k) (ne : P x f.k ≠ 1) : Exact x r := by
  have e := u.period; rw [nested, f.eqn] at e
  have v := f.orderPrime ne (by rw [nested, Nat.mul_comm, f.eqn, e])
  refine ⟨Nat.zero_lt_of_lt f.small, e, ?_⟩
  intro i hi li bad
  have q : P (P x f.p) i = 1 := by rw [nested, Nat.mul_comm, ← nested, bad, po]
  obtain ⟨j,hj⟩ := u.divides q
  have less : j < f.p := Nat.lt_of_not_ge (by
    intro large; apply Nat.not_le_of_gt li
    rw [← f.eqn, Nat.mul_comm, ← hj]; exact Nat.mul_le_mul_left f.k large)
  exact v.first j (quotientPos hi hj) less (by rw [nested, hj, bad])

/-- If x^k=1 but x^p has order k, multiply by an independent p-th root of unity.
    The p-th power is unchanged, and p cannot divide k. -/
theorem repair {y : K} (u : Exact (P x f.p) f.k) (e : P x f.k=1)
    (yn : y≠1) (yp : P y f.p=1) : Exact (x*y) r := by
  have a : P (x*y) f.p = P x f.p := by rw [pm,yp,mo]
  apply f.raiseOrder (by rw [a]; exact u)
  rw [pm, e, om]; intro bad
  obtain ⟨j,hj⟩ := (f.orderPrime yn yp).divides bad
  exact u.first j (quotientPos f.pos hj) (quotientLt f.pos f.large hj) (by rw [nested, hj, e])
end Factor

namespace Listing
variable (L : Listing K n)

/-- Stronger recursion invariant: for every r*t=n find z with z^t of order r. -/
def generateAux : (fuel r t : Nat) → r ≤ fuel → 0 < r → 0 < t → r*t=n →
    {z : K // z ≠ 0 ∧ Exact (P z t) r}
  | 0, _, _, h, p, _, _ => False.elim (Nat.not_le_of_gt p h)
  | fuel+1, r, t, h, hr, ht, eq => by
    by_cases unit : r=1
    · refine ⟨1,nontriv,hr,?_,?_⟩
      · rw [po,po]
      · intro i hi li; rw [unit] at li; exact False.elim (Nat.not_le_of_gt hi (Nat.le_of_lt_succ li))
    let f := splitPrime r (Nat.lt_of_le_of_ne hr (fun e => unit e.symm))
    have small := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le f.small h)
    have et : f.k*(t*f.p)=n := by rw [Nat.mul_comm t, ← assoc, Nat.mul_comm f.k, f.eqn, eq]
    let z := generateAux fuel f.k (t*f.p) small f.pos (Nat.mul_pos ht (Nat.zero_lt_of_lt f.large)) et
    have u : Exact (P (P z.val t) f.p) f.k := by rw [nested]; exact z.property.2
    by_cases e : P (P z.val t) f.k=1
    · have lt : f.k*t < n := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right f.small ht) (Nat.le_of_eq eq)
      let v := L.avoid (f.k*t) (Nat.mul_pos f.pos ht) lt
      have yp : P (P v.val (f.k*t)) f.p = 1 := by rw [nested, assoc, et]; exact L.fermat v.property.1
      refine ⟨z.val * P v.val f.k, nzmul z.property.1 (pnz v.property.1 _), ?_⟩
      rw [pm, nested]; exact f.repair u e v.property.2 yp
    · exact ⟨z.val, z.property.1, f.raiseOrder u e⟩

def generator (hn : 0<n) : Generator K (n+1) := by
  let w := L.generateAux n n 1 (Nat.le_refl _) hn Nat.zero_lt_one (Nat.mul_one _)
  have v : Exact w.val n := by have u := w.property.2; rw [p1] at u; exact u
  exact ⟨w.val, w.property.1, by rw [ps,v.period,om], v.distinct w.property.1⟩
end Listing

end Spectra.Short
