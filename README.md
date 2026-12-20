# Permutation spectra of two mock automorphisms in characteristic two

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-18-000146.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000146)
[PALOMAR-2026-12-18-000146](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000146)

Let $q=2^e$ with $e\ge 2$. The extension spectrum $S_q(f)$ consists of the positive integers $m$ for which $f$ permutes $\mathbb F_{q^m}$.

**Both parts of [Question 8.5](https://arxiv.org/abs/2607.20829v1) have an exact answer.** For every divisor $\ell>1$ of $q-1$, the polynomials

$$
V_\ell(X)=X+\bigl(X^{\ell-1}(X^q-X)\bigr)^2,
\qquad
P(X)=X+X^4+X^{2q+2}
$$

satisfy $S_q(V_\ell)=S_q(P)=\{1\}$. Taking the least prime divisor gives precisely $v_q$ in equation (9). Both polynomials fix the base field pointwise and have derivative one. In particular $P$ is a one-variable mock automorphism of degree $2(q+1)$.

Theorem 6.5 of Barańczuk and Ślusarski bounds the possible permutation degrees for $v_q$. The proof here handles every $m>1$ directly. Proposition 6.7 of the paper gives the lower bound for the minimum degree among nonexceptional polynomials with derivative one and pointwise base-field identity. Together with $P$ this gives $\nu_q=2(q+1)$. The general lower bound is a result of the paper and is outside the formalization.

## Statements

[Challenge.lean](Challenge.lean) imports two Mathlib modules. Its statements use arbitrary finite fields of characteristic two with cardinality $(2^e)^m$. The displayed coefficients lie in the prime field, so for the permutation test the field size suffices. The polynomial statement also deals explicitly with every embedding of the base field. [Solution.lean](Solution.lean) proves the following declarations in namespace `Question85`.

| Declaration | Correspondence |
| --- | --- |
| `v_spectrum` | First question, with `Nat.minFac (q - 1)` in (9). |
| `v_spectrum_of_dvd` | Same spectrum for every $\ell>1$ dividing $q-1$, including composite divisors. |
| `v_collision` | For each such divisor and every $m>1$, two distinct inputs have the same image. |
| `v_residual` | In particular, collisions for $(e,m)=(2,5),(2,7),(3,5),(4,5),(5,5),(7,5)$, the six cases with $m>1$ coprime to six left by the bound in Theorem 6.5. |
| `sharp_spectrum` | Second question, permutation criterion for the displayed trinomial. |
| `sharp_mock` | Its formal derivative, degree, base-field identity and permutation criterion after mapping coefficients. |

[Bridge.lean](Spectra/Bridge.lean) constructs the internal binary field operations from `Field` and `CharP`. Inverse Frobenius supplies square roots, and `Nat.card_units` gives a bijective enumeration of the nonzero elements. The power operation agrees with ordinary exponentiation. The enumeration is used to construct a generator in [Primitive.lean](Spectra/Primitive.lean).

## The power sum for equation (9)

Put $r=q-1=\ell\rho$, $u=2\ell$, $v=u+2r$ and $N=q^m-1$. In characteristic two, $V_\ell=X+X^u+X^v$. We seek $0<k<N$ with

$$
\sum_{x\in\mathbb F_{q^m}} V_\ell(x)^k=1.
$$

A permutation would give the sum of the $k$th powers, which is zero. In the expansion by binary Frobenius, partition the set bits of $k$ among three masks $a,i,j$. Their sum is $k$ without carries. The corresponding term has exponent $E=a+ui+vj$. Summation over the field retains precisely the positive multiples of $N$, each contributing one. [Hermite.lean](Spectra/Hermite.lean) and [Fibers.lean](Spectra/Fibers.lean) implement this test.

We maintain $vk+r\le 3N$ and a unique allocation $(0,b,c)$ with $E=2N$. These conditions imply $0<k<N$. The only other possible multiple is $N$. Its binary digits are all ones. The low bit must belong to $a$ since $u,v$ are even. After removing it and dividing by two, the same argument forces every bit into $a$, contradicting $k<N$.

**Start at $m=2$.** If $\rho>1$, take $(k,b,c)=(r,\ell-2,q+1-\ell)$. The last two masks are complementary in $e$ bits, and $2\ell\le r$. If $\rho=1$, take $(1+q/2,1,q/2)$. In either case $ub+vc=2N$ and $vk+r\le 3N$. At any other hit on $2N$, divisibility by $\ell$ forces $\ell\mid a$. Comparing the deficits from $vk$ gives

$$
(u-1)a+2r(a+i)=2rb.
$$

Thus $a\le b<\ell$, so $a=0$, $i=b$ and $j=c$.

**Raise the degree by one.** Replace $(N,k,b,c)$ by

$$
(qN+r,\ qk+\rho,\ qb+\rho,\ qc).
$$

The new low block goes entirely to the middle term. The target equality follows from $u\rho=2r$, and the degree bound persists since $2\rho\le q$.

To prove uniqueness let $x,y,z$ be the low $e$ bits of the competing masks. They partition $\rho$. Reducing the target equation modulo $q$ gives

$$
q\mid D,\qquad D=(2\ell-1)x+2z,\qquad 0\le D<2q.
$$

Let $L$ be the largest power of two at most $\rho$. Since $2L$ divides $q$ and $q=\ell\rho+1<2\ell L$, we have $q+2L\le 2\ell L$. If $x$ contains the leading bit, then $D\ge (2\ell-1)L>q$. Otherwise $y+z\ge L$ and

$$
D\le (2\ell-1)\rho-(2\ell-3)L\le q-2+L-\rho<q.
$$

Hence $D=0$. This forces $(x,y,z)=(0,\rho,0)$. Removing that block recovers the preceding target equation, proving uniqueness by induction. See [Blocks.lean](Spectra/Blocks.lean), [Induction.lean](Spectra/Induction.lean) and [Permutation.lean](Spectra/Permutation.lean).

## Collisions for the trinomial

Write $\sigma x=x^q$ and $T=\sum_{i=0}^{m-1}\sigma^i$. Since $P(x)=x+(x(\sigma x+x))^2$, the two inputs $t/s$ and $(t+1)/s$ for $s\ne0$ collide if

$$
(\sigma t+t)^2=Z,\qquad Z=1+(\sigma s/s)^2+s(\sigma s)^2.
$$

For even $m$, choose $w$ of order $q+1$, put $s=1$ and take $t=w/(w+\sigma w)$. Then $\sigma^2w=w\ne\sigma w$ and $\sigma t+t=1$. For odd $m>1$, put $A(s)=1+T(\sigma s/s)$ and $B(s)=T(s(\sigma s)^2)$. It suffices to find $A(s)^2=B(s)$. Then $T(Z)=0$, and taking $t^2=\sigma Z+\sigma^3 Z+\cdots+\sigma^{m-2} Z$ solves the equation. See [Collision.lean](Spectra/Collision.lean) and [Spectrum.lean](Spectra/Spectrum.lean).

Write $e=d2^a$ with $d$ odd, and set $h=2^d$. Work in the subfield of order $h^m$. Here $\sigma$ generates the same cyclic group as the $h$th power map since $m$ is odd. Both traces land in $\mathbb F_h$, whose nonzero elements have unique cube roots. [Orbit.lean](Spectra/Orbit.lean) realizes this descent by iterated quadratic norms.

* For $h\ge8$, consider $A(s)B(s)$ as a sum of monomials on the multiplicative group. Write $y_i=\sigma^i s=s^{a_i}$ with indices modulo $m$. The $a_i$ permute $1,h,\ldots,h^{m-1}$, with $a_0=1$. The character $s^3$ occurs once. A single term $y_j y_{j+1}^2$ cannot give it. A cross term would require $a_{i+1}+a_j+2a_{j+1}=3+a_i$, since both sides are below $h^m-1$. Reduction modulo $h$ forces $i+1=j+1=0$ modulo $m$. Thus some $s$ has $AB\ne0$. Scale it by $c\in\mathbb F_h$ with $c^3=A^2/B$. Scaling preserves $A$ and multiplies $B$ by $c^3$.
* For $h=2$, both values are bits. Seek a nonzero value of $A+B+1$. With $\sigma s=s^{2^j}$, $0<j<m$ and $\gcd(j,m)=1$, the ratio trace has all cyclic shifts of the run of $j$ ones in $2^j-1$. They are distinct. The other trace has shifts of $1+2^{j+1}$ modulo $2^m-1$. When $j=m-1$ these have weight one. Otherwise a match requires $j=2$ and $3\equiv\pm1\pmod m$, impossible. A ratio term therefore survives, yielding $A=B$.

[LargeBase.lean](Spectra/LargeBase.lean) and [Binary.lean](Spectra/Binary.lean) prove the separations. [Vandermonde.lean](Spectra/Vandermonde.lean) and [Search.lean](Spectra/Search.lean) turn a surviving character into a nonzero value by polynomial interpolation.

## Verification

The toolchain is Lean 4.36.0. Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake exe cache get
lake --wfail build
lake env lean scripts/Audit.lean
lake env leanchecker Solution
scripts/verify-comparator.sh
```

The audit checks every declaration in the proof modules against `propext`, `Quot.sound` and `Classical.choice`. Only the statement placeholders in `Challenge.lean` are unfinished by design. The script adds the bundled con-ron and NanoDa checkers to Lean's default kernel using a temporary Comparator configuration. The default run requires Bubblewrap. For a trusted local checkout without Bubblewrap, `scripts/verify-comparator.sh --inadvisably-no-sandbox` disables isolation.

## Reference

Stefan Barańczuk and Tomasz Ślusarski, *Prescribed extension spectra of mock automorphisms over finite fields*, [arXiv:2607.20829v1](https://arxiv.org/abs/2607.20829v1), 23 July 2026. See Definition 1.1, equation (9), Theorem 6.5, Remark 6.6, Proposition 6.7 and Question 8.5.

[Apache License 2.0](LICENSE)
