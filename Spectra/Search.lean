module

public import Spectra.Binary
public import Spectra.Vandermonde

/-! Two finite searches for trace witnesses. The binary case uses a sum
of traces and the larger bases use their product followed by cube scaling. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra.Short
open BF Packet
variable {K : Type} [BF K] {m h n : Nat}

/-- The index and the nonzero base scalar, not just existence of a root. -/
structure Hit (s : Map K K) (m : Nat) (g : K) (limit : Nat) where
  i : Nat
  c : K
  positive : 0 < i
  bounded : i < limit
  nonzero : c ≠ 0
  fixed : s.f c = c
  valid : sq (A s m (c * P g i)) = B s m (c * P g i)

theorem unitTrace (s : Map K K) (odd : ∃ b, m=b+b+1) : A s m 1 = 0 ∧ B s m 1 = 1 := by
  obtain ⟨b,hm⟩ := odd
  unfold A B rat cub
  rw [s.one, mi _ nontriv, sq_one, mo, hm, tr_one, xx]; exact ⟨rfl,rfl⟩

theorem scaleA {s : Map K K} {c x : K} (hc : c ≠ 0) (hs : s.f c = c) (hx : x ≠ 0) :
    A s m (c*x) = A s m x := by
  unfold A rat; rw [s.mul, hs, inv_m hc hx, m4, mi c hc, om]

theorem scaleB {s : Map K K} {c x : K} (hs : s.f c = c) : B s m (c*x) = P c 3 * B s m x := by
  have e : P c 3 = c * sq c := by rw [ps, p2, mc]
  have k : s.f (P c 3) = P c 3 := by rw [s.pow, hs]
  unfold B cub
  rw [← tr_scale s m k, e, s.mul, hs, sq_mul, m4]

theorem cubeRoot {b : Nat} {x : K} (hx : x ≠ 0) (k : P x (2^(b+b+1)) = x) :
    P (P x (cubeIndex b)) 3 = x := by
  apply cancel hx
  rw [mc x, nested, Nat.mul_comm (cubeIndex b), ← ps, cubeIndexOk, Nat.mul_comm 2,
    double, k]; rfl

theorem bits {x y : K} (hx : sq x = x) (hy : sq y = y) (h : x+y+1 ≠ 0) : sq x = y := by
  have p : (x+y+1)*(x+y) = 0 := by
    rw [dm, om]; change sq (x+y) + (x+y) = 0
    rw [sq_add, hx, hy, xx]
  rw [hx]; exact sum_eq (cancel h (p.trans (mz _).symm))

namespace Frame
variable (F : Frame K h m)

def rFreq (i : Nat) := rat F.s (iter F.s F.g i)
def bFreq (i : Nat) := cub F.s (iter F.s F.g i)
def ratioBlock := block (fun i => atom (F.rFreq i)) m
def cubeBlock := block (fun i => atom (F.bFreq i)) m
def productRow (i : Nat) := block (fun j => atom (F.rFreq i * F.bFreq j)) m
def thinPacket := join F.ratioBlock F.cubeBlock
def widePacket := join F.cubeBlock (block F.productRow m)
def thinSignal (t : Nat) := A F.s m (P F.g t) + B F.s m (P F.g t) + 1
def wideSignal (t : Nat) := A F.s m (P F.g t) * B F.s m (P F.g t)

omit [BF K] in
theorem rowSize (f : Nat → K) : (block (fun i => atom (f i)) m).weight = m := by
  rw [blockWeight (m:=1) _ (fun _ => rfl), Nat.mul_one]

theorem thinSize : F.thinPacket.weight = m+m := by
  change F.ratioBlock.weight + F.cubeBlock.weight = _
  unfold ratioBlock cubeBlock; rw [rowSize, rowSize]

theorem wideSize : F.widePacket.weight = m+m*m := by
  change F.cubeBlock.weight + (block F.productRow m).weight = _
  unfold cubeBlock productRow; rw [rowSize, blockWeight (m:=m) _ (fun i => rowSize _)]

theorem ratioExpansion (t : Nat) : A F.s m (P F.g t) = 1 + S m (fun i => P (F.rFreq i) t) := by
  have a : rat F.s (P F.g t) = P (rat F.s F.g) t := by unfold rat; rw [F.s.pow, pm, pi F.nz]
  unfold A tr rFreq; rw [a]; apply congrArg (fun u => 1 + u); apply se; intro i _
  rw [iter_pow, iter_rat F.s F.nz]

theorem cubeExpansion (t : Nat) : B F.s m (P F.g t) = S m (fun i => P (F.bFreq i) t) := by
  have a : cub F.s (P F.g t) = P (cub F.s F.g) t := by unfold cub sq; rw [F.s.pow, pm, pm]
  unfold B tr bFreq; rw [a]; apply se; intro i _; rw [iter_pow, iter_cub]

theorem thinExpansion (t : Nat) : F.thinSignal t = F.thinPacket.values t := by
  unfold thinSignal; rw [F.ratioExpansion, F.cubeExpansion, aa 1, ac _ 1, ax]
  change _ = F.ratioBlock.total (fun x => P x t) + F.cubeBlock.total (fun x => P x t)
  unfold ratioBlock cubeBlock; rw [blockTotal, blockTotal]; rfl

theorem wideExpansion (t : Nat) : F.wideSignal t = F.widePacket.values t := by
  unfold wideSignal; rw [F.ratioExpansion, F.cubeExpansion, dm, om]
  change _ = F.cubeBlock.total (fun x => P x t) + (block F.productRow m).total (fun x => P x t)
  unfold cubeBlock; rw [blockTotal, blockTotal, ← ms]
  apply congrArg (fun u => S m (fun i => P (F.bFreq i) t) + u)
  apply se; intro i _; unfold productRow; rw [blockTotal, ← sm]; apply se; intro j _
  exact (pm ..).symm

/-- The thin (binary) signal is allowed to hit a common zero. -/
theorem thinKey (G : Frame K 2 (n+1)) : Single (rat G.s G.g) G.thinPacket := by
  apply Single.left
  · apply firstBlock (n:=n) (z:=rat G.s G.g) (f:=fun i => atom (G.rFreq i)) (.atom rfl)
    exact fun i hi hn => .atom (G.thinRat hi hn)
  · exact noBlock (fun i _ => .atom (G.thinCub i))

/-- Last diagonal frequency g³ survives in every large-base packet. -/
theorem wideKey (G : Frame K h (n+1)) (hh : 4 < h) : Single G.tone G.widePacket := by
  apply Single.right (noBlock fun j _ => .atom (G.noCube hh j))
  apply Single.right
  · apply noBlock; intro i hi; apply noBlock; intro j hj
    exact .atom fun e => Nat.ne_of_lt hi (G.diagonal hh (Nat.lt_succ_of_lt hi) hj e).1
  · apply Single.right
    · apply noBlock; intro j hj
      exact .atom fun e => Nat.ne_of_lt hj (G.diagonal hh (Nat.lt_succ_self n) (Nat.lt_succ_of_lt hj) e).2
    · exact .atom G.lastTone

def binary (G : Frame K 2 (n+1)) : Hit G.s (n+1) G.g ((n+1)+(n+1)) := by
  let z := sample G.thinKey G.thinSignal G.thinExpansion
  have bound := Nat.lt_of_lt_of_le z.property.1 (Nat.le_of_eq G.thinSize)
  have ne := z.property.2
  have pos : 0 < z.val := by
    apply Nat.pos_of_ne_zero; intro e; apply ne
    unfold thinSignal; rw [e, pz, (unitTrace G.s G.odd).1, (unitTrace G.s G.odd).2, za, xx]
  refine ⟨z.val, 1, pos, bound, nontriv, G.s.one, ?_⟩
  rw [om]
  have a := G.traceA (G.memPow z.val) (pnz G.nz z.val)
  have b := G.traceB (G.memPow z.val)
  rw [G.power, p2] at a b
  exact bits a b ne

def large (G : Frame K h (n+1)) (hh : 4 < h) (b : Nat) (base : h=2^(b+b+1)) :
    Hit G.s (n+1) G.g ((n+1)+(n+1)*(n+1)) := by
  let z := sample (G.wideKey hh) G.wideSignal G.wideExpansion
  have bound := Nat.lt_of_lt_of_le z.property.1 (Nat.le_of_eq G.wideSize)
  have ne := z.property.2
  have pos : 0 < z.val := by
    apply Nat.pos_of_ne_zero; intro e; apply ne
    unfold wideSignal; rw [e, pz, (unitTrace G.s G.odd).1, zm]
  let x := P G.g z.val
  let a := A G.s (n+1) x
  let t := B G.s (n+1) x
  have hx : x ≠ 0 := pnz G.nz _
  change a*t ≠ 0 at ne
  have ha : a ≠ 0 := fun e => ne (by rw [e, zm])
  have ht : t ≠ 0 := fun e => ne (by rw [e, mz])
  let y := sq a * t⁻¹
  have hy : y ≠ 0 := nzmul (sq_nz ha) (invnz ht)
  have fy : G.H.f y = y := by
    have fa : G.H.f a = a := G.traceA (G.memPow _) hx
    have ft : G.H.f t = t := G.traceB (G.memPow _)
    unfold y; rw [G.H.mul, G.H.square, G.H.inv ht, fa, ft]
  let c := P y (cubeIndex b)
  have hc : c ≠ 0 := pnz hy _
  have fc : G.s.f c = c := by
    have f : G.H.f c = c := by unfold c; rw [G.H.pow, fy]
    rw [G.jump, iter_fixed G.H f]
  have rc : P c 3 = y := cubeRoot hy (by rw [← base, ← G.power, fy])
  refine ⟨z.val, c, pos, bound, hc, fc, ?_⟩
  rw [scaleA hc fc hx, scaleB fc, rc]
  exact (divback (sq a) ht).symm
end Frame

end Spectra.Short
