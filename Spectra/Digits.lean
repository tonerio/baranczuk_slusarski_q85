module

public import Spectra.Fibers

/-! Splitting binary masks without carries and adjoining a low block of bits. -/

@[expose] public section

set_option genInjectivity false
set_option autoImplicit false

namespace Spectra
namespace Arith

theorem gap {a b : Nat} (h : a≤b) : ∃ t, b=a+t := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step h ih => obtain ⟨t,e⟩ := ih; exact ⟨t+1,congrArg Nat.succ e⟩

theorem dist (x y z : Nat) : (x+y)*z=x*z+y*z := by rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]
theorem assoc (x y z : Nat) : x*y*z=x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ,ih,Nat.mul_succ y,Nat.mul_add]
theorem four (x y z w : Nat) : x+y+(z+w)=x+z+(y+w) := by
  rw [Nat.add_assoc,Nat.add_left_comm y z,Nat.add_assoc]
theorem twice (x : Nat) : 2*x=x+x := by rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
theorem powStep (n : Nat) : 2^(n+1)=2^n+2^n := by rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
theorem line (x y : Nat) : x+x+(y+y)=x+y+(x+y) := four ..
theorem lineL (x y : Nat) : x+x+1+(y+y)=x+y+(x+y)+1 := by rw [Nat.succ_add,line]
theorem lineR (x y : Nat) : x+x+(y+y+1)=x+y+(x+y)+1 := by rw [← Nat.add_assoc,line]

theorem vmul {r a : Nat} (h : r ∣ a) (x : Nat) : r ∣ a*x := by
  obtain ⟨t,e⟩ := h; exact ⟨t*x, by rw [e,assoc]⟩
theorem vadd {r a b : Nat} (h : r ∣ a) (g : r ∣ b) : r ∣ a+b := by
  obtain ⟨t,e⟩ := h; obtain ⟨u,f⟩ := g; exact ⟨t+u,by rw [e,f,Nat.mul_add]⟩
/-- Addition without carries, expressed recursively without bitwise library lemmas. -/
inductive Free : Nat → Nat → Prop where
  | nil : Free 0 0
  | zero {x y} : Free x y → Free (x+x) (y+y)
  | left {x y} : Free x y → Free (x+x+1) (y+y)
  | right {x y} : Free x y → Free (x+x) (y+y+1)

theorem pack {k a b c : Nat} (w : Split k a b c) : a+(b+c)=k ∧ Free a (b+c) := by
  induction w with
  | nil => exact ⟨rfl,.nil⟩
  | skip w ih => rw [line]; exact ⟨(line ..).trans (by rw [ih.1]), .zero ih.2⟩
  | left w ih => rw [line]; exact ⟨(lineL ..).trans (by rw [ih.1]), .left ih.2⟩
  | mid w ih => rw [lineL]; exact ⟨(lineR ..).trans (by rw [ih.1]), .right ih.2⟩
  | right w ih => rw [lineR]; exact ⟨(lineR ..).trans (by rw [ih.1]), .right ih.2⟩

theorem halfLT {x Q : Nat} (h : x+x<Q+Q) : x<Q := by
  apply Nat.lt_of_not_ge; intro bad; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.add_le_add bad bad))
theorem incLT {x Q : Nat} (h : x<Q) : x+x+1<Q+Q := by
  have t := Nat.add_le_add h h; rw [Nat.succ_add] at t; exact t

theorem Free.top {x y : Nat} (w : Free x y) (e : Nat) (a : x<2^e) (b : y<2^e) : x+y<2^e := by
  induction e generalizing x y with
  | zero =>
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a),Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b)]; exact Nat.zero_lt_succ _
  | succ e ih =>
    rw [powStep] at a b ⊢
    cases w with
    | nil => exact a
    | zero w => rw [line]; have h := ih w (halfLT a) (halfLT b); exact Nat.add_lt_add h h
    | left w => rw [lineL]; exact incLT (ih w (halfLT (Nat.lt_of_succ_lt a)) (halfLT b))
    | right w => rw [lineR]; exact incLT (ih w (halfLT a) (halfLT (Nat.lt_of_succ_lt b)))

theorem liftHalf (e h v : Nat) :
    2^e*h+v+(2^e*h+v)=2^(e+1)*h+(v+v) := by rw [four, powStep,dist]

/-- Every pair of complementary blocks is a valid allocation. -/
theorem complementary {e x y : Nat} (h : x+y+1=2^e) : Split (x+y) 0 x y := by
  induction e generalizing x y with
  | zero =>
    have z : x+y=0 := Nat.succ.inj h
    have a := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right x y) (Nat.le_of_eq z))
    rw [a,Nat.zero_add] at z; rw [a,z]; exact .nil
  | succ e ih =>
    rw [powStep] at h
    cases Short.halve x with
    | inl ex =>
      obtain ⟨i,rfl⟩ := ex
      cases Short.halve y with
      | inl ey =>
        obtain ⟨j,rfl⟩ := ey; rw [line] at h; exact False.elim (dbl_ne _ _ h)
      | inr oy =>
        obtain ⟨j,rfl⟩ := oy; rw [lineR] at h ⊢
        have t : i+j+1=2^e := by apply dbl_inj; rw [Nat.succ_add]; exact h
        exact .right (ih t)
    | inr ox =>
      obtain ⟨i,rfl⟩ := ox
      cases Short.halve y with
      | inl ey =>
        obtain ⟨j,rfl⟩ := ey; rw [lineL] at h ⊢
        have t : i+j+1=2^e := by apply dbl_inj; rw [Nat.succ_add]; exact h
        exact .mid (ih t)
      | inr oy =>
        obtain ⟨j,rfl⟩ := oy
        have z : i+i+1+(j+j+1)=(i+j+1)+(i+j+1) := by
          rw [← Nat.add_assoc _ (j+j) 1,lineL,Nat.succ_add (i+j) (i+j+1)]; rfl
        rw [z] at h; exact False.elim (dbl_ne _ _ h)

theorem pad0 (e x y : Nat) : 2^(e+1)*x+(y+y)=2^e*x+y+(2^e*x+y) := (liftHalf ..).symm
theorem pad1 (e x y : Nat) : 2^(e+1)*x+(y+y+1)=2^e*x+y+(2^e*x+y)+1 := by rw [← Nat.add_assoc,pad0]

theorem padBlock {k b c : Nat} (w : Split k 0 b c) {e ρ : Nat} (l : ρ<2^e) :
    Split (2^e*k+ρ) 0 (2^e*b+ρ) (2^e*c) := by
  induction e generalizing ρ with
  | zero => rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l),Nat.one_mul,Nat.one_mul,Nat.one_mul]; exact w
  | succ e ih =>
    rw [powStep] at l
    cases Short.halve ρ with
    | inl even =>
      obtain ⟨y,rfl⟩ := even; rw [pad0,pad0,powStep,dist]
      exact .skip (ih (halfLT l))
    | inr odd =>
      obtain ⟨y,rfl⟩ := odd; rw [pad1,pad1,powStep,dist]
      exact .mid (ih (halfLT (Nat.lt_of_succ_lt l)))

end Arith
end Spectra
