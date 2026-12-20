module

public import Spectra.Hermite
public import Spectra.Orbit

/-! Reindexing a sum under an injective self-map of a finite list. A mismatch
of moments gives a repeated value. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
open BF
variable {K : Type} [BF K]

def Distinct (n : Nat) (f : Nat → K) := ∀ i j, i<n → j<n → f i = f j → i=j
def Cover (n : Nat) (f g : Nat → K) := ∀ i, i<n → ∃ j, j<n ∧ f i = g j

def patch (g : Nat → K) (j : Nat) (x : K) (i : Nat) := if i=j then x else g i

theorem patchSum (g : Nat → K) (p : K → K) (j : Nat) (x : K) {n : Nat} (h : j<n) :
    S n (fun i => p (patch g j x i)) + p (g j) = S n (fun i => p (g i)) + p x := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero j h)
  | succ n ih =>
    rw [ss,ss n (fun i => p (g i))]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl t =>
      have u : patch g j x n = g n := by unfold patch; rw [ite_eq_right (fun e => Nat.ne_of_lt t e.symm)]
      rw [u,aa,ac (p (g n)),← aa,ih t,aa,ac (p x),aa]
    | inr t =>
      rw [t]
      have same : S n (fun i => p (patch g n x i)) = S n (fun i => p (g i)) := by
        apply se; intro i hi; unfold patch; rw [ite_eq_right (Nat.ne_of_lt hi)]
      rw [same]; unfold patch; rw [ite_eq_left rfl,aa,ac (p x),aa]

theorem reindex {n : Nat} {f g : Nat → K} (u : Distinct n f) (c : Cover n f g) (p : K → K) :
    S n (fun i => p (f i)) = S n (fun i => p (g i)) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    obtain ⟨j,hj,e⟩ := c n (Nat.lt_succ_self _)
    have un : Distinct n f := fun i l hi hl => u i l (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hl)
    have cn : Cover n f (patch g j (g n)) := by
      intro i hi; obtain ⟨l,hl,b⟩ := c i (Nat.lt_succ_of_lt hi)
      have d : l ≠ j := by
        intro eq; rw [eq,← e] at b
        exact Nat.ne_of_lt hi (u i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _) b)
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with
      | inl a => exact ⟨l,a,by unfold patch; rw [ite_eq_right d]; exact b⟩
      | inr a =>
        have lt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun t => d (a.trans t.symm))
        exact ⟨j,lt,by unfold patch; rw [ite_eq_left rfl,← a]; exact b⟩
    rw [ss, ss n (fun i => p (g i)), ih un cn,e]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl t => exact patchSum g p j _ t
    | inr t =>
      rw [t]; apply congrArg (fun y => y + p (g n)); apply se; intro i hi
      unfold patch; rw [ite_eq_right (Nat.ne_of_lt hi)]

structure RepeatAt (n : Nat) (f : Nat → K) where
  i : Nat
  j : Nat
  left : i<n
  right : j<n
  apart : i≠j
  same : f i = f j

def locate (f : Nat → K) (x : K) : (n : Nat) → (∀ i, i<n → f i ≠ x) ⊕' {i : Nat // i<n ∧ f i=x}
  | 0 => .inl (fun i h => False.elim (Nat.not_lt_zero i h))
  | n+1 => if h : f n=x then .inr ⟨n,Nat.lt_succ_self _,h⟩ else
    match locate f x n with
    | .inr a => .inr ⟨a.val, Nat.lt_succ_of_lt a.property.1,a.property.2⟩
    | .inl d => .inl (fun i hi => by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl lt => exact d i lt
        | inr eq => rw [eq]; exact h)

def repeatSearch (f : Nat → K) : (n : Nat) → (Distinct n f) ⊕' RepeatAt n f
  | 0 => .inl (fun i _ h => False.elim (Nat.not_lt_zero i h))
  | n+1 => match repeatSearch f n with
    | .inr a => .inr ⟨a.i,a.j,Nat.lt_succ_of_lt a.left,Nat.lt_succ_of_lt a.right,a.apart,a.same⟩
    | .inl d => match locate f (f n) n with
      | .inr a => .inr ⟨a.val,n,Nat.lt_succ_of_lt a.property.1,Nat.lt_succ_self _,Nat.ne_of_lt a.property.1,a.property.2⟩
      | .inl g => .inl (fun i j hi hj e => by
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | inl il => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
            | inl jl => exact d i j il jl e
            | inr jl => rw [jl] at e; exact False.elim (g i il e)
          | inr il => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
            | inl jl => rw [il] at e; exact False.elim (g j jl e.symm)
            | inr jl => exact il.trans jl.symm)

def fromMoment {n : Nat} (g : Nat → K) (f p : K → K) (u : Distinct n g) (c : Cover n (fun i => f (g i)) g)
    (bad : S n (fun i => p (f (g i))) ≠ S n (fun i => p (g i))) : Collision f :=
  match repeatSearch (fun i => f (g i)) n with
  | .inl a => False.elim (bad (reindex a c p))
  | .inr a => ⟨g a.i,g a.j,fun e => a.apart (u _ _ a.left a.right e),a.same⟩

structure Cycle (K : Type) [BF K] (d : Nat) where
  z : K
  group : UnitAt (d+d+1) z
  unique : Unique z (d+d)
  all : ∀ x : K, x ≠ 0 → P x (d+d+1)=1 → ∃ i, i < d+d+1 ∧ x = P z i

namespace Cycle
variable {d : Nat} (G : Cycle K d)
def points (i : Nat) := if i=d+d+1 then 0 else P G.z i

theorem last : G.points (d+d+1) = 0 := by unfold points; rw [ite_eq_left rfl]
theorem prev {i : Nat} (h : i<d+d+1) : G.points i = P G.z i := by unfold points; rw [ite_eq_right (Nat.ne_of_lt h)]
theorem dist : Distinct (d+d+1+1) G.points := by
  intro i j hi hj e
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
  | inl l => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl r => rw [G.prev l,G.prev r] at e; exact G.unique (Nat.le_of_lt_succ l) (Nat.le_of_lt_succ r) e
    | inr r => rw [G.prev l,r,G.last] at e; exact False.elim (pnz G.group.nz _ e)
  | inr l => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl r => rw [l,G.last,G.prev r] at e; exact False.elim (pnz G.group.nz _ e.symm)
    | inr r => exact l.trans r.symm

theorem full (f : K → K) (fixes : ∀ x, P x (d+d+1+1)=x → P (f x) (d+d+1+1)=f x) :
    Cover (d+d+1+1) (fun i => f (G.points i)) G.points := by
  intro i hi; by_cases e : f (G.points i)=0
  · exact ⟨_, Nat.lt_succ_self _,e.trans G.last.symm⟩
  · have input : P (G.points i) (d+d+1+1)=G.points i := by
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl lt => rw [G.prev lt,ps,pInter G.z i,G.group.period,po,om]
      | inr eq => rw [eq,G.last,ps,mz]
    have period : P (f (G.points i)) (d+d+1)=1 := by
      apply cancel e; rw [mc,← ps,fixes _ input,mo]
    obtain ⟨j,hj,w⟩ := G.all _ e period
    exact ⟨_,Nat.lt_succ_of_lt hj,w.trans (G.prev hj).symm⟩

theorem circ (p : K → K) (z : p 0=0) : S (d+d+1+1) (fun i => p (G.points i)) = S (d+d+1) (fun i => p (P G.z i)) := by
  rw [ss,G.last,z,az]; apply se; intro i hi; rw [G.prev hi]

theorem member (i : Nat) : UnitAt (d+d+1) (P G.z i) := by
  refine ⟨pnz G.group.nz _, ?_⟩; rw [pInter,G.group.period,po]
end Cycle

def tri (u v : Nat) (x : K) := x + P x u + P x v

theorem p0 {k : Nat} (h : 0<k) : P (0:K) k = 0 := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ _ => exact mz _

theorem tri0 {u v : Nat} (hu : 0<u) (hv : 0<v) : tri u v (0:K) = 0 := by unfold tri; rw [p0 hu,p0 hv,az,az]

/-- For the paper's V_q use u=2ℓ, v=2ℓ+2(q-1). Input is a bit allocation and
    uniqueness for the indicated character, not a claimed collision or enumeration. -/
def hermitePair {d k u v a b c n : Nat} (G : Cycle K d) (card : d+d+1+1=2^n) (hu : 0<u) (hv : 0<v) (hk : 0<k) (lt : k≤d+d)
    (w : Split k a b c) (hit1 : freq G.z (P G.z u) (P G.z v) 1 a b c = 1)
    (only : ∀ i j l, Split k i j l → freq G.z (P G.z u) (P G.z v) 1 i j l = 1 → i=a ∧ j=b ∧ l=c) :
    Collision (tri u v : K → K) := by
  have good := uniqueMoment w G.group (G.member u) (G.member v) UnitAt.one hit1 only
  have ne : P G.z k ≠ 1 := fun e => Nat.ne_of_lt hk (G.unique (Nat.zero_le _) lt e.symm)
  have ref := basicZero (G.member k) ne
  have closed (x : K) (h : P x (d+d+1+1)=x) : P (tri u v x) (d+d+1+1)=tri u v x := by
    rw [card,← Short.frobPower] at h ⊢
    unfold tri; rw [Map.add,Map.add,Map.pow,Map.pow,h]
  apply fromMoment G.points (tri u v) (fun x => P x k) G.dist (G.full _ closed)
  rw [G.circ (fun x => P (tri u v x) k) (by rw [tri0 hu hv,p0 hk]),G.circ (fun x => P x k) (p0 hk)]
  have a1 : S (d+d+1) (fun i => P (tri u v (P G.z i)) k) = 1 := by
    refine Eq.trans ?_ good; unfold mom; apply se; intro i _
    unfold poly tri; rw [po,mo,pInter G.z u,pInter G.z v]
  have a0 : S (d+d+1) (fun i => P (P G.z i) k) = 0 := (se _ (fun i _ => pInter G.z i k)).trans ref
  rw [a1,a0]; exact nontriv

end Spectra
