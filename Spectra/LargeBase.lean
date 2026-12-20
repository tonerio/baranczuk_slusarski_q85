module

public import Spectra.Orbit

/-! Isolation of the cubic frequency in the product of traces over the
descended base of order at least eight. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF
variable {K : Type} [BF K]

/-- Clear only the one negative power occurring in a product frequency. -/
theorem clearDen {a b c t : K} (ha : a ≠ 0) (e : b * a⁻¹ * c = t) : b * c = t * a := by
  rw [← e, ma b a⁻¹, mc a⁻¹, ← ma, divback _ ha]

theorem clearRatio {a b x y : K} (ha : a ≠ 0) (hx : x ≠ 0) (e : b * a⁻¹ = y * x⁻¹) :
    y*a = b*x := by
  have j := clearDen (c:=x) ha (t:=y) (by rw [e, divback _ hx])
  exact j.symm

namespace Wide
variable {h n : Nat}

def low : Nat → Nat
  | 0 => 1
  | _+1 => 0

def high (h : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => h^i

theorem splitDigit (h i : Nat) : h^i = h*high h i + low i := by
  cases i with
  | zero => rfl
  | succ i => exact (Nat.pow_succ h _).trans (Nat.mul_comm _ _)

theorem lowLe (i : Nat) : low i ≤ 1 := by cases i with
  | zero => exact Nat.le_refl _
  | succ _ => exact Nat.zero_le _

theorem joinLow (h a b u v : Nat) : h*a+u+(h*b+v)=h*(a+b)+(u+v) := by
  rw [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm u, Nat.add_assoc]

theorem obstruction {a b c d : Nat} (hh : 4 < h) (cd : c=0 → d≠0)
    (e : h^b + (h^c + (h^d + h^d)) = 3 + h^a) : b=0 ∧ d=0 := by
  have e' : low b + (low c + (low d + low d)) = low a + 3 := by
    rw [Nat.add_comm 3, splitDigit h b, splitDigit h c, splitDigit h d, splitDigit h a,
        joinLow h _ _ (low d) (low d), joinLow h _ _ (low c), joinLow h _ _ (low b), Nat.add_assoc (h*high h a)] at e
    have u := Nat.add_le_add (lowLe b) (Nat.add_le_add (lowLe c) (Nat.add_le_add (lowLe d) (lowLe d)))
    have v := Nat.add_le_add_right (lowLe a) 3
    exact lowDigit (Nat.lt_of_le_of_lt u hh) (Nat.lt_of_le_of_lt v hh) e
  have ge : 3 ≤ low b + (low c + (low d + low d)) := by rw [e']; exact Nat.le_add_left _ _
  cases d with
  | succ d =>
    have lt : low b + (low c + (low (d+1) + low (d+1))) ≤ 2 := Nat.add_le_add (lowLe b) (lowLe c)
    exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans ge lt))
  | zero =>
    cases c with
    | zero => exact False.elim (cd rfl rfl)
    | succ c =>
      cases b with
      | zero => exact ⟨rfl,rfl⟩
      | succ b => exact False.elim (Nat.not_succ_le_self 2 ge)

theorem four {a b c d : Nat} (hh : 4 < h) (ha : a ≤ h^n) (hb : b ≤ h^n) (hc : c ≤ h^n) (hd : d ≤ h^n) :
    a + (b + (c+d)) < h^(n+1) := by
  apply Nat.lt_of_le_of_lt (Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hc hd)))
  have k := Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos (n:=n) (Nat.zero_lt_of_lt hh))
  rw [Nat.pow_succ]
  rw [Nat.mul_succ _ 3, Nat.mul_succ _ 2, Nat.mul_two, Nat.add_assoc, Nat.add_assoc] at k
  exact k

theorem above {i : Nat} (hh : 4 < h) : 4 < h^(i+1) :=
  Nat.lt_of_lt_of_le hh (Nat.le_trans (Nat.le_of_eq (expOne h).symm)
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hh) (Nat.succ_le_succ (Nat.zero_le _))))

theorem cubeHigh {c d : Nat} (hh : 4 < h) (cd : c=0 → d≠0) : 3 < h^c + (h^d + h^d) := by
  cases c with
  | succ c => exact Nat.lt_of_lt_of_le (Nat.lt_trans (by decide) (above hh)) (Nat.le_add_right _ _)
  | zero =>
    cases d with
    | zero => exact False.elim (cd rfl rfl)
    | succ d =>
      exact Nat.lt_of_lt_of_le (Nat.lt_trans (by decide : 3 < 4) (above (i:=d) hh))
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
end Wide

namespace Frame
variable {h n : Nat} (F : Frame K h (n+1))

def tone : K := F.g * sq F.g

theorem noAdjacent {j c d : Nat} (x : iter F.s F.g j = P F.g (h^c))
    (y : iter F.s F.g (j+1) = P F.g (h^d)) (hc : c=0) (hd : d=0) : False := by
  rw [hc, Nat.pow_zero, p1] at x
  rw [step, x, hd, Nat.pow_zero, p1] at y
  exact F.noReturn Nat.zero_lt_one (Nat.lt_trans Nat.one_lt_two F.many) y

theorem toneP : F.tone = P F.g 3 := by unfold tone; rw [ps, p2, mc]

theorem digitCub {j c d : Nat} (x : iter F.s F.g j = P F.g (h^c))
    (y : iter F.s F.g (j+1) = P F.g (h^d)) :
    cub F.s (iter F.s F.g j) = P F.g (h^c + (h^d + h^d)) := by
  unfold cub sq; rw [← step, x, y, pa, pa]

theorem noCube (hh : 4 < h) (j : Nat) : cub F.s (iter F.s F.g j) ≠ F.tone := by
  obtain ⟨c,hc,ec⟩ := F.digit j
  obtain ⟨d,hd,ed⟩ := F.digit (j+1)
  have ge := Wide.cubeHigh hh (F.noAdjacent ec ed)
  have lt : h^c+(h^d+h^d) < h^(n+1) := by
    have t := Wide.four hh (Nat.zero_le (h^n)) (Nat.pow_le_pow_right F.hpos (Nat.le_of_lt_succ hc))
      (Nat.pow_le_pow_right F.hpos (Nat.le_of_lt_succ hd)) (Nat.pow_le_pow_right F.hpos (Nat.le_of_lt_succ hd))
    rw [Nat.zero_add] at t; exact t
  intro e; rw [F.digitCub ec ed, F.toneP] at e
  exact Nat.ne_of_lt ge (F.distinct (Nat.zero_lt_of_lt ge) lt (by decide) (Nat.lt_trans ge lt) e).symm

/-- Only the last diagonal term has frequency g³. After clearing the denominator,
    both sides have four terms. The low base-h digit already forces both indices. -/
theorem diagonal (hh : 4 < h) {i j : Nat} (hi : i < n+1) (hj : j < n+1)
    (e : rat F.s (iter F.s F.g i) * cub F.s (iter F.s F.g j) = F.tone) : i=n ∧ j=n := by
  obtain ⟨a,ha,ea⟩ := F.digit i
  obtain ⟨b,hb,eb⟩ := F.digit (i+1)
  obtain ⟨c,hc,ec⟩ := F.digit j
  obtain ⟨d,hd,ed⟩ := F.digit (j+1)
  have u := clearDen (iter_nz F.s F.nz i) e
  rw [← step, eb, F.digitCub ec ed, F.toneP, ea, ← pa, ← pa] at u
  have upper {a : Nat} (w : a < n+1) : h^a ≤ h^n := Nat.pow_le_pow_right F.hpos (Nat.le_of_lt_succ w)
  have ll := Wide.four hh (upper hb) (upper hc) (upper hd) (upper hd)
  have one : 1 ≤ h^n := Nat.pow_pos F.hpos
  have rr := Wide.four hh (upper ha) one one one
  rw [Nat.add_comm (h^a)] at rr
  have eq := F.distinct (Nat.lt_of_lt_of_le (Nat.pow_pos F.hpos) (Nat.le_add_right _ _)) ll
    (Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right _ _)) rr u
  have both := Wide.obstruction hh (F.noAdjacent ec ed) eq
  have last {l t : Nat} (hl : l < n+1) (et : iter F.s F.g (l+1) = P F.g (h^t)) (ht : t=0) : l=n := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with less|same
    · exact False.elim (F.noReturn (Nat.zero_lt_succ l) (Nat.succ_lt_succ less) (by rw [et, ht, Nat.pow_zero, p1]))
    · exact same
  exact ⟨last hi eb both.1, last hj ed both.2⟩

theorem lastTone : rat F.s (iter F.s F.g n) * cub F.s (iter F.s F.g n) = F.tone := by
  unfold rat cub tone
  rw [← step, F.perm F.mem, ← ma, divback _ (iter_nz F.s F.nz n)]
end Frame

end Spectra.Short
