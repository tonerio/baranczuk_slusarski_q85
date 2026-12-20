module

public import Spectra.Primitive
public import Spectra.Trace

/-! Conversion of an enumeration of the units to a collision in odd
extension degree. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
variable {K : Type} [BF K] {e m : Nat}

abbrev Presentation (K : Type) [BF K] (e m : Nat) := Listing K (2^(e*m)-1)

theorem subOne {n : Nat} (h : 1<n) : 0<n-1 ∧ n-1+1=n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => exact ⟨Nat.lt_of_succ_lt_succ h, rfl⟩

def primitive (L : Presentation K e m) (he : 0 < e) (hm : 2 < m) : Generator K (2^(e*m)) := by
  have h : 1 < 2^(e*m) := expLt Nat.one_lt_two (Nat.mul_pos he (Nat.zero_lt_of_lt hm))
  exact (subOne h).2 ▸ L.generator (subOne h).1

/-- Input is only a perfect binary field and a bijective enumeration of its
    2^(em)-1 nonzero elements. All generator and descent obligations are proved. -/
def solve (L : Presentation K e m) (he : 0<e) (hm : 2<m) (odd : ∃ b, m=b+b+1) : Witness K e m :=
  solveGenerator (primitive L he hm) he hm odd

def collision (L : Presentation K e m) (he : 0<e) (hm : 2<m) (odd : ∃ b, m=b+b+1) :
    Collision (polynomial e (K:=K)) := (solve L he hm odd).pair odd

theorem traceWitness (L : Presentation K e m) (he : 0<e) (hm : 2<m) (odd : ∃ b, m=b+b+1) :
    ∃ r : K, r ≠ 0 ∧ 1 + S m (fun i => P (P r (2*2^e - 2)) ((2^e)^i)) =
      S m (fun i => P (P r (2*2^e + 1)) ((2^e)^i)) := by
  let w := solve L he hm odd
  exact ⟨w.r,w.nz,w.equality⟩

theorem notInjective (L : Presentation K e m) (he : 0<e) (hm : 2<m) (odd : ∃ b, m=b+b+1) :
    ¬ (∀ x y : K, polynomial e x = polynomial e y → x=y) := by
  let c := collision L he hm odd
  exact fun inj => c.apart (inj c.x c.y c.same)

end Spectra.Short
