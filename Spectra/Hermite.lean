module

public import Spectra.Powers

/-! A characteristic-two power sum indexed by assignments of the set bits
of its exponent to three monomials. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
open BF
variable {K : Type} [BF K]

/-- Low bit first, with exactly one owner of every set bit. Leading zeroes are harmless. -/
inductive Split : Nat → Nat → Nat → Nat → Prop where
  | nil : Split 0 0 0 0
  | skip {k a b c} : Split k a b c → Split (k+k) (a+a) (b+b) (c+c)
  | left {k a b c} : Split k a b c → Split (k+k+1) (a+a+1) (b+b) (c+c)
  | mid {k a b c} : Split k a b c → Split (k+k+1) (a+a) (b+b+1) (c+c)
  | right {k a b c} : Split k a b c → Split (k+k+1) (a+a) (b+b) (c+c+1)

theorem dbl_inj {a b : Nat} (h : a+a=b+b) : a=b := by
  cases Nat.lt_trichotomy a b with
  | inl lt => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add lt lt) h)
  | inr r => cases r with
    | inl e => exact e
    | inr gt => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add gt gt) h.symm)
theorem dbl_ne (a b : Nat) : a+a+1 ≠ b+b := by
  apply noParity (a:=a+a) (b:=b+b)
  · exact ⟨a,by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]⟩
  · exact ⟨b,by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]⟩

theorem ppSq (x : K) (n : Nat) : P x (n+n) = P (sq x) n := by rw [pa]; exact (pm x x n).symm
theorem pSquare (x : K) (n : Nat) : P (sq x) n = sq (P x n) := pm x x n
theorem pInter (x : K) (n m : Nat) : P (P x n) m = P (P x m) n := by
  induction m with
  | zero => exact (po _).symm
  | succ m ih => rw [ps, ih, ps x m, pm]

theorem basicZero {N : Nat} {x : K} (h : UnitAt N x) (e : x ≠ 1) : S N (P x) = 0 := by
  apply cancel (nzsum (show (1:K) ≠ x from fun a => e a.symm)); rw [geom, h.period, xx, mz]

def freq (x y z g : K) (a b c : Nat) := P x a * (P y b * (P z c * g))
def poly (x y z : K) (i : Nat) := P x i + P y i + P z i
def mom (N : Nat) (x y z g : K) (k : Nat) := S N (fun i => P (poly x y z i) k * P g i)

theorem freq0 (x y z g : K) : freq x y z g 0 0 0 = g := by unfold freq; rw [pz,pz,pz,om,om,om]
theorem fe (x y z g : K) (a b c : Nat) :
    freq x y z g (a+a) (b+b) (c+c) = freq (sq x) (sq y) (sq z) g a b c := by
  unfold freq; rw [ppSq,ppSq,ppSq]
theorem fl (x y z g : K) (a b c : Nat) :
    freq x y z g (a+a+1) (b+b) (c+c) = freq (sq x) (sq y) (sq z) (x*g) a b c := by
  unfold freq; rw [ps,ppSq,ppSq,ppSq,ma,ml x,ml x]
theorem fm (x y z g : K) (a b c : Nat) :
    freq x y z g (a+a) (b+b+1) (c+c) = freq (sq x) (sq y) (sq z) (y*g) a b c := by
  unfold freq; rw [ps,ppSq,ppSq,ppSq,ma,ml y]
theorem fr (x y z g : K) (a b c : Nat) :
    freq x y z g (a+a) (b+b) (c+c+1) = freq (sq x) (sq y) (sq z) (z*g) a b c := by
  unfold freq; rw [ps,ppSq,ppSq,ppSq,ma]

theorem mom0 (N : Nat) (x y z g : K) : mom N x y z g 0 = S N (P g) := by
  apply se; intro i _; exact om _
theorem polySq (x y z : K) (i : Nat) : sq (poly x y z i) = poly (sq x) (sq y) (sq z) i := by
  unfold poly; rw [sq_add,sq_add,pSquare,pSquare,pSquare]
theorem momEven (N : Nat) (x y z g : K) (k : Nat) :
    mom N x y z g (k+k) = mom N (sq x) (sq y) (sq z) g k := by
  apply se; intro i _; rw [ppSq,polySq]
theorem momOdd (N : Nat) (x y z g : K) (k : Nat) : mom N x y z g (k+k+1) =
    mom N (sq x) (sq y) (sq z) (x*g) k + mom N (sq x) (sq y) (sq z) (y*g) k +
    mom N (sq x) (sq y) (sq z) (z*g) k := by
  unfold mom; rw [← sa, ← sa]; apply se; intro i _
  rw [ps,ppSq,polySq,ma,pm,pm,pm,← md,← md,← dm,← dm]; rfl

def Killed (k : Nat) (x y z g : K) := ∀ a b c, Split k a b c → freq x y z g a b c ≠ 1

theorem emptyMoment {N k a b c : Nat} (w : Split k a b c) {x y z g : K}
    (hx : UnitAt N x) (hy : UnitAt N y) (hz : UnitAt N z) (hg : UnitAt N g)
    (h : Killed k x y z g) : mom N x y z g k = 0 := by
  induction w generalizing x y z g with
  | nil =>
    have m := h 0 0 0 .nil; rw [freq0] at m; rw [mom0]; exact basicZero hg m
  | skip w ih =>
    rw [momEven]; apply ih (hx.mul hx) (hy.mul hy) (hz.mul hz) hg
    intro a b c t e; exact h _ _ _ (.skip t) ((fe _ _ _ _ _ _ _).trans e)
  | left w ih | mid w ih | right w ih =>
    have u {t : K} (ht : UnitAt N t) := ih (x:=sq x) (y:=sq y) (z:=sq z) (hx.mul hx) (hy.mul hy) (hz.mul hz) ht
    rw [momOdd, u (hx.mul hg) (by intro a b c t; rw [← fl]; exact h _ _ _ (.left t)),
        u (hy.mul hg) (by intro a b c t; rw [← fm]; exact h _ _ _ (.mid t)),
        u (hz.mul hg) (by intro a b c t; rw [← fr]; exact h _ _ _ (.right t)), az, az]

/-- Exactly one carry-free assignment survives. This proves the field-valued
    moment, not just the parity of an externally computed coefficient. -/
theorem uniqueMoment {d k a b c : Nat} (w : Split k a b c) {x y z g : K}
    (hx : UnitAt (d+d+1) x) (hy : UnitAt (d+d+1) y) (hz : UnitAt (d+d+1) z) (hg : UnitAt (d+d+1) g)
    (hit1 : freq x y z g a b c = 1)
    (only : ∀ i j l, Split k i j l → freq x y z g i j l = 1 → i=a ∧ j=b ∧ l=c) :
    mom (d+d+1) x y z g k = 1 := by
  induction w generalizing x y z g with
  | nil =>
    rw [freq0] at hit1; rw [mom0,hit1]; exact (se _ (g:=fun _ => (1:K)) (fun i _ => po i)).trans (oneSum d _)
  | skip w ih =>
    rw [fe] at hit1; rw [momEven]; apply ih (hx.mul hx) (hy.mul hy) (hz.mul hz) hg hit1
    intro i j l t e
    obtain ⟨u,v,r⟩ := only _ _ _ (.skip t) ((fe _ _ _ _ _ _ _).trans e)
    exact ⟨dbl_inj u,dbl_inj v,dbl_inj r⟩
  | left w ih =>
    rw [fl] at hit1; rw [momOdd]
    have z0 {t : K} (ht : UnitAt (d+d+1) t) := emptyMoment w (x:=sq x) (y:=sq y) (z:=sq z) (hx.mul hx) (hy.mul hy) (hz.mul hz) ht
    rw [z0 (hy.mul hg) (by intro i j l t e; rw [← fm] at e; exact dbl_ne _ _ (only _ _ _ (.mid t) e).1.symm),
        z0 (hz.mul hg) (by intro i j l t e; rw [← fr] at e; exact dbl_ne _ _ (only _ _ _ (.right t) e).1.symm), az, az]
    apply ih (x:=sq x) (y:=sq y) (z:=sq z) (hx.mul hx) (hy.mul hy) (hz.mul hz) (hx.mul hg) hit1
    intro i j l t e; rw [← fl] at e
    obtain ⟨u,v,r⟩ := only _ _ _ (.left t) e
    exact ⟨dbl_inj (Nat.succ.inj u),dbl_inj v,dbl_inj r⟩
  | mid w ih =>
    rw [fm] at hit1; rw [momOdd]
    have z0 {t : K} (ht : UnitAt (d+d+1) t) := emptyMoment w (x:=sq x) (y:=sq y) (z:=sq z) (hx.mul hx) (hy.mul hy) (hz.mul hz) ht
    rw [z0 (hx.mul hg) (by intro i j l t e; rw [← fl] at e; exact dbl_ne _ _ (only _ _ _ (.left t) e).1),
        z0 (hz.mul hg) (by intro i j l t e; rw [← fr] at e; exact dbl_ne _ _ (only _ _ _ (.right t) e).2.1.symm), za, az]
    apply ih (x:=sq x) (y:=sq y) (z:=sq z) (hx.mul hx) (hy.mul hy) (hz.mul hz) (hy.mul hg) hit1
    intro i j l t e; rw [← fm] at e
    obtain ⟨u,v,r⟩ := only _ _ _ (.mid t) e
    exact ⟨dbl_inj u,dbl_inj (Nat.succ.inj v),dbl_inj r⟩
  | right w ih =>
    rw [fr] at hit1; rw [momOdd]
    have z0 {t : K} (ht : UnitAt (d+d+1) t) := emptyMoment w (x:=sq x) (y:=sq y) (z:=sq z) (hx.mul hx) (hy.mul hy) (hz.mul hz) ht
    rw [z0 (hx.mul hg) (by intro i j l t e; rw [← fl] at e; exact dbl_ne _ _ (only _ _ _ (.left t) e).1),
        z0 (hy.mul hg) (by intro i j l t e; rw [← fm] at e; exact dbl_ne _ _ (only _ _ _ (.mid t) e).2.1), za, za]
    apply ih (x:=sq x) (y:=sq y) (z:=sq z) (hx.mul hx) (hy.mul hy) (hz.mul hz) (hz.mul hg) hit1
    intro i j l t e; rw [← fr] at e
    obtain ⟨u,v,r⟩ := only _ _ _ (.right t) e
    exact ⟨dbl_inj u,dbl_inj v,dbl_inj (Nat.succ.inj r)⟩

end Spectra
