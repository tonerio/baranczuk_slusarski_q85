module

public import Spectra.Isolation
public import Spectra.Presentation

/-! The enumeration gives a cyclic group for the moment argument. For the
sharp polynomial it gives either a two-cycle or an odd-degree trace witness. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
open BF
open Short (Listing Presentation polynomial frob frobPower polynomialFormula)
variable {K : Type} [BF K]

/-- Kronecker delta replacement. This supplies surjectivity without choosing
    a discrete logarithm by any noncomputational operation. -/
theorem markSingle {n j : Nat} {g : Nat → K} (u : Distinct n g) (hj : j<n) :
    S n (fun i => if g i=g j then (1:K) else 0) = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    rw [ss]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl h =>
      have e : g n ≠ g j := fun a => Nat.ne_of_lt h (u _ _ (Nat.lt_succ_of_lt h) (Nat.lt_succ_self _) a.symm)
      rw [ite_eq_right e,az]
      exact ih (fun i k hi hk => u i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hk)) h
    | inr h =>
      rw [h,ite_eq_left rfl]
      have z : S n (fun i => if g i = g n then (1:K) else 0) = 0 := by
        apply s0; intro i hi; exact ite_eq_right (fun a => Nat.ne_of_lt hi (u _ _ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _) a))
      rw [z,za]

def asCycle {d : Nat} (L : Listing K (d+d+1)) : Cycle K d := by
  let G := L.generator (Nat.zero_lt_succ _)
  have h : UnitAt (d+d+1) G.g := by
    refine ⟨G.nz,?_⟩; exact L.fermat G.nz
  have uniq : Unique G.g (d+d) := by
    intro i j li lj e
    exact Nat.succ.inj (G.distinct (Nat.zero_lt_succ i) (Nat.succ_lt_succ (Nat.lt_succ_of_le li))
      (Nat.zero_lt_succ j) (Nat.succ_lt_succ (Nat.lt_succ_of_le lj)) (by rw [ps,ps,e]))
  refine ⟨G.g,h,uniq,?_⟩
  intro y hy _; obtain ⟨j,hj,eq⟩ := L.onto y hy
  have u : Distinct (d+d+1) (P G.g) := fun _ _ l r => uniq (Nat.le_of_lt_succ l) (Nat.le_of_lt_succ r)
  have cov : Cover (d+d+1) (P G.g) L.x := by
    intro i _; obtain ⟨k,hk,e⟩ := L.onto (P G.g i) (pnz G.nz _); exact ⟨k,hk,e.symm⟩
  have a := reindex u cov (fun r => if r=L.x j then (1:K) else 0)
  rw [markSingle L.inj hj] at a
  cases locate (P G.g) (L.x j) (d+d+1) with
  | inr w => exact ⟨w.val,w.property.1,eq.symm.trans w.property.2.symm⟩
  | inl bad => exact False.elim (nontriv (a.symm.trans (s0 _ (fun i hi => ite_eq_right (bad i hi)))))

/-- (q^(2b)−1)/(q+1), computed without integer division. -/
def evenIndex (r : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => evenIndex r b * ((r+1)*(r+1)) + r

theorem evenIndexEq (r b : Nat) : (r+1+1) * evenIndex r b + 1 = (r+1)^(b+b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have base : (r+1+1)*r+1 = (r+1)*(r+1) := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.mul_succ]
    change (r+1+1) * (evenIndex r b * ((r+1)*(r+1)) + r) + 1 = _
    rw [Nat.mul_add, Nat.add_assoc, base, ← Arith.assoc, ← Nat.succ_mul]
    change ((r+1+1)*evenIndex r b + 1) * ((r+1)*(r+1)) = _
    rw [ih, Nat.succ_add, ← Arith.assoc]
    change (r+1)^(b+b)*(r+1)*(r+1) = (r+1)^(b+b+1+1)
    rw [Nat.pow_succ _ (b+b+1),Nat.pow_succ _ (b+b)]

def orderTwo {q n : Nat} (s : Map K K) (rule : ∀ x, s.f x = P x q) (L : Listing K n)
    (t : Nat) (ht : 0<t) (l : t<n) (eq : (q+1)*t=n) : Collision (sharp s) := by
  let a := L.avoid t ht l
  let w := P a.val t
  have nz : w≠0 := pnz a.property.1 _
  have norm : s.f w*w=1 := by
    rw [rule]; change P (P a.val t) (q+1)=1
    rw [Short.nested,Nat.mul_comm,eq,L.fermat a.property.1]
  have mv : s.f w ≠ w := by
    intro h; rw [h] at norm
    exact a.property.2 (sq_inj (show sq w = sq 1 from norm.trans sq_one.symm))
  have ret : s.f (s.f w) = w := by
    apply cancel (s.nz nz); rw [mc,← s.mul,norm,s.one]
  exact evenPair s w mv ret

def evenInListing {e m : Nat} (L : Presentation K e m) (he : 0<e) (hm : 1<m) (b : Nat) (ev : m=b+b) :
    Collision (polynomial e (K:=K)) := by
  let q := 2^e
  let r := q-1
  have pq : 1<q := Short.expLt Nat.one_lt_two he
  have re : r+1=q := (Short.subOne pq).2
  have z : (q+1)*evenIndex r b+1 = 2^(e*m) := by
    rw [Short.expMul,ev]; change _ = q^(b+b); rw [← re,evenIndexEq]
  have card : 1<2^(e*m) := Short.expLt Nat.one_lt_two (Nat.mul_pos he (Nat.zero_lt_of_lt hm))
  have eq : (q+1)*evenIndex r b=2^(e*m)-1 := Nat.succ.inj (z.trans (Short.subOne card).2.symm)
  have nz : 0<evenIndex r b := by
    cases Nat.eq_zero_or_pos (evenIndex r b) with
    | inr p => exact p
    | inl a => rw [a,Nat.mul_zero] at eq; exact False.elim (Nat.ne_of_lt (Short.subOne card).1 eq)
  have lt : evenIndex r b < 2^(e*m)-1 := by
    rw [← eq,Nat.succ_mul]; exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.zero_lt_of_lt pq) nz)
  let w := orderTwo (frob e) (frobPower e) L (evenIndex r b) nz lt eq
  exact ⟨w.x,w.y,w.apart,(polynomialFormula e _).trans (w.same.trans (polynomialFormula e _).symm)⟩

/-- No supplied generator, trace root, collision, subfield, or parity case. -/
def sharpPair {e m : Nat} (L : Presentation K e m) (he : 0<e) (hm : 1<m) :
    Collision (polynomial e (K:=K)) :=
  match Short.halve m with
  | .inl ev => evenInListing L he hm ev.val ev.property
  | .inr od => Short.collision L he (by
      cases Nat.lt_or_eq_of_le hm with
      | inl h => exact h
      | inr h =>
        have f : 1+1 = od.val+od.val+1 := h.trans od.property
        exact False.elim (dbl_ne _ _ f.symm)) ⟨od.val,od.property⟩

theorem baseIdentity {e : Nat} (L : Presentation K e 1) (he : 0<e) (x : K) : polynomial e x = x := by
  rw [polynomialFormula]; apply baseFixed; rw [frobPower]
  by_cases h : x=0
  · rw [h,p0 (Nat.pow_pos (by decide))]
  · have a := L.fermat h; rw [Nat.mul_one] at a
    have b := Short.subOne (show 1<2^e from Short.expLt Nat.one_lt_two he)
    rw [← b.2,ps,a,om]

theorem exactSharp {e m : Nat} (L : Presentation K e m) (he : 0<e) (hm : 0<m) :
    (∀ x y : K, polynomial e x = polynomial e y → x=y) ↔ m=1 := by
  constructor
  · intro inj; cases Nat.lt_or_eq_of_le hm with
    | inr a => exact a.symm
    | inl a => let c := sharpPair L he a; exact False.elim (c.apart (inj _ _ c.same))
  · intro one; subst m; intro x y e1; rw [baseIdentity L he,baseIdentity L he] at e1; exact e1

end Spectra
