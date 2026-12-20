module

public import Spectra.LargeBase

/-! Separation of the ratio frequency from all cubic frequencies over the
binary base, including carries modulo the multiplicative group order. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF
variable {K : Type} [BF K]

namespace Binary

theorem samePowers {a b c : Nat} (e : 2^b + 2^c = 2^a) : 2^b = 2^c := by
  have le {u v : Nat} (d : 2^u + 2^v = 2^a) : 2^u ≤ 2^v := by
    have h : 2^u < 2^a := by rw [← d]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    have j := gap Nat.one_lt_two h
    rw [Nat.mul_two, ← d] at j
    exact Nat.le_of_not_lt fun t => Nat.not_le_of_gt (Nat.add_lt_add_left t _) j
  exact Nat.le_antisymm (le e) (le ((Nat.add_comm _ _).trans e))

theorem evenPower {a : Nat} (ha : 0 < a) : ∃ u, 2^a = 2*u := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a => exact ⟨2^a,(Nat.pow_succ _ _).trans (Nat.mul_comm _ _)⟩

theorem mismatch {u v : Nat} (e : 2*u = 2*v + 1) : False :=
  Nat.ne_of_lt Nat.zero_lt_one (lowDigit (a:=u) (b:=v) (by decide : 0 < 2) Nat.one_lt_two e)

theorem pairNe {a b c : Nat} (ha : 0 < a) (hb : 0 < b) : 2^a + 2^b ≠ 2^c+1 := by
  intro e
  cases c with
  | zero =>
    have h := Nat.add_lt_add (expLt Nat.one_lt_two ha) (expLt Nat.one_lt_two hb)
    exact Nat.ne_of_lt h e.symm
  | succ c =>
    obtain ⟨x,hx⟩ := evenPower ha
    obtain ⟨y,hy⟩ := evenPower hb
    obtain ⟨z,hz⟩ := evenPower (Nat.zero_lt_succ c)
    rw [hx, hy, hz, ← Nat.mul_add] at e
    exact mismatch e

theorem carry {a b c : Nat} (ha : 0 < a) (e : 2^b + 2^c + 1 = 2^a) :
    (2^b=1 ∧ 2^c=2) ∨ (2^b=2 ∧ 2^c=1 ∧ 2^a=4) := by
  have first {u : Nat} (h : 2^0 + 2^u + 1 = 2^a) : 2^u=2 := by
    rw [Nat.add_comm (2^0), Nat.add_assoc] at h
    exact samePowers (c:=1) h
  by_cases x : b=0
  · rw [x] at e ⊢; exact Or.inl ⟨rfl, first e⟩
  by_cases y : c=0
  · rw [y, Nat.add_comm (2^b)] at e
    have hb := first e
    rw [hb] at e
    exact Or.inr ⟨hb, by rw [y], e.symm⟩
  obtain ⟨u,hu⟩ := evenPower ha
  obtain ⟨v,hv⟩ := evenPower (Nat.pos_of_ne_zero x)
  obtain ⟨w,hw⟩ := evenPower (Nat.pos_of_ne_zero y)
  rw [hu, hv, hw, ← Nat.mul_add] at e
  exact False.elim (mismatch e.symm)

variable {n a b c : Nat}

theorem atMost (hb : b < n+1) (hc : c < n+1) : 2^b + 2^c ≤ 2^(n+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hb))
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hc))

theorem below (hn : 0 < n) (hc : c < n+1) : 2^c + 1 < 2^(n+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_lt_add_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hc))
    (expLt Nat.one_lt_two hn)

/-- Account explicitly for the cyclic carry at 2^(n+1)-1. -/
theorem classify (F : Frame K 2 (n+1)) (ha : 0 < a) (la : a < n+1) (hb : b < n+1) (hc : c < n+1)
    (e : P F.g (2^b + 2^c + 1) = P F.g (2^a)) :
    (2^b=2^c ∧ 2^a=2) ∨ (2^b=1 ∧ 2^c=2) ∨ (2^b=2 ∧ 2^c=1 ∧ 2^a=4) := by
  have lt := expLt Nat.one_lt_two la
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  rcases Nat.lt_or_eq_of_le (atMost hb hc) with lo|top
  · rcases Nat.lt_or_eq_of_le lo with l|equal
    · exact Or.inr (carry ha (F.distinct (Nat.zero_lt_succ _) l pos lt e))
    · change 2^b+2^c+1=2^(n+1) at equal
      rw [equal, F.cycle] at e
      exact False.elim (Nat.ne_of_lt (expLt Nat.one_lt_two ha)
        (F.distinct Nat.zero_lt_one F.card pos lt ((p1 _).trans e)))
  · rw [top, ps, F.cycle] at e
    have k : 2 < 2^(n+1) := expLt Nat.one_lt_two (Nat.lt_trans Nat.one_lt_two F.many)
    exact Or.inl ⟨samePowers top, F.distinct pos lt (by decide) k (e.symm.trans (p2 _).symm)⟩
end Binary

namespace Frame
variable {n : Nat} (F : Frame K 2 (n+1))

theorem nonfixed : F.s.f F.g ≠ F.g := F.noReturn Nat.zero_lt_one (Nat.lt_trans Nat.one_lt_two F.many)

theorem headDigit : ∃ a, 0 < a ∧ a < n+1 ∧ F.s.f F.g = P F.g (2^a) :=
  F.degree 1 Nat.zero_lt_one (Nat.lt_trans Nat.one_lt_two F.many)

theorem thinRat {i : Nat} (hi : i < n+1) (hn : i ≠ 0) : rat F.s (iter F.s F.g i) ≠ rat F.s F.g := by
  intro h
  obtain ⟨a,ha,la,ea⟩ := F.headDigit
  obtain ⟨b,hb,lb,eb⟩ := F.degree i (Nat.pos_of_ne_zero hn) hi
  obtain ⟨c,lc,ec⟩ := F.digit (i+1)
  have e := clearRatio (iter_nz F.s F.nz i) F.nz h
  rw [← step, ea, eb, ec, ← pa, ← ps] at e
  have pos : 0 < n := Nat.lt_trans Nat.zero_lt_one (Nat.lt_of_succ_lt_succ F.many)
  have rc := Binary.below pos lc
  rcases Nat.lt_or_eq_of_le (Binary.atMost la lb) with l|top
  · have na : 0 < 2^a + 2^b := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_right _ _)
    exact Binary.pairNe ha hb (F.distinct na l (Nat.zero_lt_succ _) rc e)
  · rw [top, F.cycle] at e
    exact Nat.ne_of_lt (Nat.succ_lt_succ (Nat.pow_pos (a:=2) (n:=c) (by decide)))
      (F.distinct Nat.zero_lt_one F.card (Nat.zero_lt_succ _) rc ((p1 _).trans e))

theorem shortPeriod (j : Nat) (e : P F.g (2^(2^j)) = F.g) : False := by
  apply F.primitiveOrbit (i:=1) Nat.zero_lt_one (Nat.lt_trans Nat.one_lt_two F.many)
  apply undoJump F.odd F.mem j 1
  rw [Nat.mul_one, F.ip]; exact e

theorem unshift {x y : K} (i : Nat) (e : iter F.s x i = iter F.s y i) : x=y := by
  induction i with
  | zero => exact e
  | succ i ih => exact ih (F.s.inj e)

theorem thinCub (i : Nat) : cub F.s (iter F.s F.g i) ≠ rat F.s F.g := by
  intro h
  obtain ⟨a,ha,la,ea⟩ := F.headDigit
  obtain ⟨b,lb,eb⟩ := F.digit i
  obtain ⟨c,lc,ec⟩ := F.sqDigit rfl (i+1)
  have e := congrArg (fun y => y * F.g) h
  change cub F.s (iter F.s F.g i) * F.g = rat F.s F.g * F.g at e
  unfold cub rat at e
  rw [divback _ F.nz, ← step, ec, eb, ea, ← pa, ← ps] at e
  rcases Binary.classify F ha la lb lc e with ⟨bc,aa⟩|⟨bb,cc⟩|⟨bb,cc,aa⟩
  · have u : F.g = sq (F.s.f F.g) := by
      apply F.unshift i
      have id : iter F.s (sq (F.s.f F.g)) i = sq (iter F.s F.g (i+1)) := by
        unfold sq; rw [iter_mul, iter_comm, step]
      rw [id, ec, eb, bc]
    rw [aa] at ea
    rw [ea, ← p2, nested] at u
    exact F.shortPeriod 1 u.symm
  · rw [bb, p1] at eb
    rw [step, eb, cc, p2] at ec
    exact F.nonfixed (sq_inj ec)
  · rw [aa] at ea
    rw [bb] at eb
    rw [step, eb, F.s.pow, ea, ← p2, nested, nested, cc, p1] at ec
    exact F.shortPeriod 2 ec
end Frame

end Spectra.Short
