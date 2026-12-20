module

public import Spectra.Orbit

/-! Products over enumerations, Fermat’s identity and avoidance of the roots
of a power equation of degree smaller than the group order. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF
variable {K : Type} [BF K] {n : Nat}

/-- A listing of K* of length n. No cyclicity, orders, orbit data or subfields. -/
structure Listing (K : Type) [BF K] (n : Nat) where
  x : Nat → K
  nz : ∀ i, i < n → x i ≠ 0
  inj : ∀ i j, i < n → j < n → x i = x j → i=j
  onto : ∀ y, y ≠ 0 → ∃ i, i < n ∧ x i = y

/-- Bounded decidable minimum, with an explicit complement if empty. -/
def least (p : Nat → Prop) (test : ∀ i, Decidable (p i)) : (n : Nat) →
    (∀ i, i < n → ¬p i) ⊕' {i : Nat // i < n ∧ p i ∧ ∀ j, j < i → ¬p j}
  | 0 => .inl (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | n+1 => match least p test n with
    | .inr k => .inr ⟨k.val, Nat.lt_succ_of_lt k.property.1, k.property.2⟩
    | .inl all => match test n with
      | .isTrue h => .inr ⟨n, Nat.lt_succ_self n, h, all⟩
      | .isFalse h => .inl (by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|eq
        · exact all i l
        · rw [eq]; exact h)

namespace Product

def prod (f : Nat → K) : Nat → K
  | 0 => 1
  | n+1 => prod f n * f n

theorem next (f : Nat → K) (n : Nat) : prod f (n+1) = prod f n * f n := rfl

theorem eqProd {f g : Nat → K} (e : ∀ i, i < n → f i = g i) : prod f n = prod g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next, next, ih (fun i hi => e i (Nat.lt_succ_of_lt hi)), e n (Nat.lt_succ_self _)]

def update (f : Nat → K) (j : Nat) (y : K) (i : Nat) := if i=j then y else f i

theorem unchanged (f : Nat → K) {j : Nat} (y : K) (hj : n ≤ j) : prod (update f j y) n = prod f n := by
  apply eqProd; intro i hi; exact ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hj))

theorem replace (f : Nat → K) {j : Nat} (y : K) (hj : j < n) :
    prod (update f j y) n * f j = prod f n * y := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    rw [next, next]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with less|eq
    · have u : update f j y n = f n := ite_eq_right (fun e => Nat.ne_of_lt less e.symm)
      rw [u, ma, mc (f n), ← ma, ih less, ma, mc y, ma]
    · rw [eq, unchanged f y (Nat.le_refl _)]
      have u : update f n y n = y := ite_eq_left rfl
      rw [u, ma, mc y, ma]

theorem permutation {f g : Nat → K} (sep : ∀ i j, i<n → j<n → f i=f j → i=j)
    (covered : ∀ i, i<n → ∃ j, j<n ∧ g j=f i) : prod f n = prod g n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    obtain ⟨j, hj, gj⟩ := covered n (Nat.lt_succ_self _)
    let g' := update g j (g n)
    have shrink : ∀ i, i<n → ∃ k, k<n ∧ g' k=f i := by
      intro i hi
      obtain ⟨k,hk,ek⟩ := covered i (Nat.lt_succ_of_lt hi)
      have diff : k ≠ j := by
        intro e; rw [e, gj] at ek
        exact Nat.ne_of_lt hi (sep i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _) ek.symm)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lk|en
      · exact ⟨k,lk,(show g' k = g k from ite_eq_right diff).trans ek⟩
      · have lj := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun e => diff (en.trans e.symm))
        rw [en] at ek
        exact ⟨j,lj,(show g' j = g n from ite_eq_left rfl).trans ek⟩
    rw [next, next, ih (fun i k a b => sep i k (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b)) shrink, ← gj]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with less|eq
    · exact replace _ _ less
    · unfold g'; rw [eq, unchanged g (g n) (Nat.le_refl _)]

theorem scale (f : Nat → K) (y : K) (n : Nat) : prod (fun i => y * f i) n = P y n * prod f n := by
  induction n with
  | zero => exact (mo _).symm
  | succ n ih => rw [next, ih, next, ps, m4]

theorem nonzero {f : Nat → K} (h : ∀ i, i<n → f i ≠ 0) : prod f n ≠ 0 := by
  induction n with
  | zero => exact nontriv
  | succ n ih => exact nzmul (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self _))
end Product

/-- Monic polynomial functions in Horner form, without a polynomial library. -/
def Monic : Nat → (K → K) → Prop
  | 0, f => ∀ x, f x=1
  | d+1, f => ∃ g c, Monic d g ∧ ∀ x, f x=x*g x+c

namespace Monic

theorem one {f : K → K} (h : ∀ x, f x=1) : Monic 0 f := h
theorem step {d : Nat} {f g : K → K} (c : K) (h : Monic d g) (e : ∀ x, f x=x*g x+c) :
    Monic (d+1) f := ⟨g,c,h,e⟩

theorem power (k : Nat) : Monic (K:=K) k (fun x => P x k) := by
  induction k with
  | zero => exact .one (fun _ => rfl)
  | succ k ih => exact .step 0 ih (fun x => by rw [ps, az, mc])

theorem shifted {d : Nat} (hd : 0 < d) : Monic (K:=K) d (fun x => P x d + 1) := by
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero _ hd)
  | succ d => exact .step 1 (power d) (fun x => by rw [ps, mc])

theorem divide {d : Nat} {f : K → K} (h : Monic (d+1) f) (a : K) :
    ∃ g, Monic d g ∧ ∀ x, f x + f a = (x+a) * g x := by
  induction d generalizing f with
  | zero =>
    obtain ⟨g,c,hg,e⟩ := h
    have t : ∀ x, g x = 1 := hg
    refine ⟨fun _ => 1, .one (fun _ => rfl), ?_⟩
    intro x; rw [e, e, t, t, mo, mo, mo, a4, xx, az]
  | succ d ih =>
    obtain ⟨g,c,hg,e⟩ := h
    obtain ⟨q,hq,t⟩ := ih hg
    refine ⟨fun x => x*q x + g a, .step (g a) hq (fun _ => rfl), ?_⟩
    intro x; rw [e, e, a4, xx, az, md (x+a), ml (x+a), ← t, md, dm, ← aa, xa]

theorem roots {d : Nat} {f : K → K} (h : Monic d f) (L : Listing K n) (hd : d<n)
    (z : ∀ i, i ≤ d → f (L.x i) = 0) : False := by
  induction d generalizing f with
  | zero =>
    have e : ∀ x, f x=1 := h
    exact nontriv ((e _).symm.trans (z 0 (Nat.le_refl _)))
  | succ d ih =>
    obtain ⟨g,hg,eq⟩ := h.divide (L.x (d+1))
    apply ih hg (Nat.lt_trans (Nat.lt_succ_self _) hd)
    intro i hi
    have li : i<d+1 := Nat.lt_succ_of_le hi
    have ne := nzsum (x:=L.x i) (y:=L.x (d+1)) (fun e => Nat.ne_of_lt li (L.inj _ _ (Nat.lt_trans li hd) hd e))
    apply cancel ne
    rw [← eq, z _ (Nat.le_of_lt li), z _ (Nat.le_refl _), az, mz]
end Monic

namespace Listing
variable (L : Listing K n)
include L

theorem fermat {y : K} (hy : y ≠ 0) : P y n = 1 := by
  have eq : Product.prod (fun i => y*L.x i) n = Product.prod L.x n :=
    Product.permutation (fun i j hi hj e => L.inj i j hi hj (cancel hy e))
      (fun i hi => L.onto _ (nzmul hy (L.nz _ hi)))
  rw [Product.scale] at eq
  apply cancel (Product.nonzero L.nz)
  rw [mc, eq, mo]

/-- For any 0 < d < n select y ≠ 0 with y^d ≠ 1. -/
def avoid (d : Nat) (hd : 0 < d) (lt : d < n) : {y : K // y ≠ 0 ∧ P y d ≠ 1} :=
  match least (fun i => P (L.x i) d ≠ 1) (fun _ => inferInstance) n with
  | .inr k => ⟨_, L.nz k.val k.property.1, k.property.2.1⟩
  | .inl all => False.elim (by
    apply (Monic.shifted hd).roots L lt; intro i hi
    have u := Decidable.byContradiction (all i (Nat.lt_of_le_of_lt hi lt))
    rw [u, xx])
end Listing

end Spectra.Short
