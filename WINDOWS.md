# Prescribing the locations of a sequence with squarefree pair sums

27 December 2026 (UTC) · [Theorem in Lean](SquarefreeSums/Windows/Theorem.lean) · [Earlier bound and notation](PROOF.md) · [Audit](Audit.lean)

Instead of enumerating a union at the end, we choose one integer in **each** prescribed interval, in order. The intervals can be short compared with their distance from zero. The choice can also avoid a finite set determined by all the earlier choices. This allows quite accurate control of successive gaps and unique sums of every fixed order on explicit tails.

## The discrete theorem

Indices start at zero. All logarithms are natural. Put $L_j=j2^j$, $Z_j=2^{32768 L_j}$. Let $x_n,z_n$ be nonnegative integers such that

$$
z_n\ge Z_{64},\qquad
z_n\ge\exp(2^{19}\sqrt{n/\log n})\quad(n\ge 2^{146}),
$$

$$
x_n+z_n^{128}\le\min(x_{n+1}, z_n^{367})\qquad(n\ge 0).
$$

For each $n$ and each finite set $D$ of nonnegative integers with $|D|\le n$, allow an arbitrary set $F(n,D)$ of at most $z_n^{125}-n$ forbidden nonnegative integers.

**Theorem** (Lean declaration `squarefree_sums_windows`). There is a strictly increasing sequence of positive squarefree integers $a_n\equiv1\pmod 4$ with

$$
x_n\le a_n<x_n+z_n^{128},\qquad
a_n\notin F(n,\{a_0,\ldots,a_{n-1}\}),
$$

such that $a_i+a_j$ is squarefree for **all** $i,j$, including $i=j$.

The windows must be prescribed in advance. We do not claim a bound for extending an arbitrary externally supplied prefix. The proof first finds one table of signs for all windows. Having done that it can deal with every allowed set of exclusions at the current step.

## 1. Scales and rows

We use the signs, weights, and local sieve of [the earlier argument](PROOF.md). Given $n$, write $Z=z_n$, $X=x_n$ and $H=Z^{128}$. For $j\ge64$ put $Y_j=jL_j$ and $t_j=jL_j^2$. Choose $j$ with $n<t_j$ and $Z_j\le Z$. Indeed, use $64$ for $n<t_{64}=2^{146}$. If $t_i\le n<t_{i+1}$, take $j=i+1$. Then $\log n\le10i$, whence $L_i\le4\sqrt{n/\log n}$ and

$$
\log Z_{i+1}\le 32768\cdot 4 L_i\le2^{19}\sqrt{n/\log n}.
$$

Take $P$ to be the odd primes up to $Y_j$, $U=2^{8j}$, $T=t_j+1$ and $k=2048\cdot2^j$. From [§4](PROOF.md#4-parameters-and-the-old-terms) we have $2^{|P|}\le Z_j$, $16T\le U$ and $(U^2)^k=Z_j$. In particular $n+4\le Z$.

Orient each opposite pair of nonzero residues modulo each odd prime square independently. Write $\xi_p$ for the sign, zero on the zero class, and $\chi_s=\prod_{p\in s}\xi_p$. For nonempty $s\subseteq P$, $0<d<Z^{12}$ coprime to $Q_s=\prod_{p\in s}p^2$, and $0\le a<d$, let $B$ be the sum of $\chi_s$ over $[X,X+H)\cap(a+d\mathbb Z)$. We claim

$$
\mathbb E B^2\le Z^{130}2^{|s|}.
$$

The important point is independence of the starting location in this bound. Let $M=dQ_s$.

* For $H<M$, the cross term for $u,v$ vanishes in expectation unless $v\equiv\pm u\bmod p^2$ for every $p\in s$. This follows by flipping one independent sign, as in [§1](PROOF.md#1-a-common-choice-of-signs). For fixed $u$, the Chinese remainder theorem gives at most $2^{|s|}$ such $v$ in the row since its entire window has length less than $M$. This gives $H2^{|s|}$.
* For $M\le H$, subtract the two prefix sums ending at $X+H$ and $X$. Complete periods have zero sum on the row by the Chinese remainder theorem. Both remainders thus have length less than $M\le H$. Their second moments are bounded by $H2^{|s|}$ as above. Use $(u-v)^2\le2u^2+2v^2$ and $4\le Z^2$.

Sum the squared biases over at most $Z$ subsets and at most $Z^{24}$ pairs $(d,a)$. The expectation is at most $Z^{156}$. After division by $Z^{160}$ it is at most

$$
Z^{-4}\le\frac1{(n+1)(n+2)}=\frac1{n+1}-\frac1{n+2}.
$$

This telescoping majorant is useful even if many windows have the same length. Over any finite collection of windows some choice of signs has total normalized cost at most one. All costs are nonnegative, so $|B|\le Z^{80}$ on every specified row. The condition for one window uses finitely many signs and is closed in the compact product of the bit spaces. Compactness supplies **one** table for the entire list.

Expanding $W_s=\prod_{p\in s}(1+\xi_p)$ now gives a row error at most $Z^{81}$ around $H/d$ for each $s\subseteq P$ with $(d,Q_s)=1$. The empty product contributes the ordinary counting discrepancy, bounded by two by subtracting prefixes. Also $0\le W_s\le Z$.

## 2. Earlier terms and the weighted sieve

Write $D$ for the $n$ previously chosen terms. Require them to be $1\bmod4$ with all pair sums squarefree. For each odd prime $p$ let $E_p=\{y\in D:\xi_p(y)\ne1\}$. Maintain the following condition for every odd prime. Either $E_p$ is empty or $|E_p|\le t_i$ for some $i\ge64$ with $p>Y_i$. Initially it holds. For every odd prime ban zero modulo $p^2$ and the negatives of $E_p$ for $p\in P$, or the negatives of all of $D$ for $p\notin P$. Call the resulting set of residues $b_p$. Its size is at most $T$.

Let $J$ be the odd primes up to $U$. At $p\in P$ set $w_p=1+\xi_p$, elsewhere put $w_p=1$. Define

$$
g_p=\frac1{p^2}\sum_{r\in b_p}w_p(r),\qquad
M_J=\prod_{p\in J}(1-g_p),\qquad
H_J=\prod_{p\in J}(1+2g_p),\qquad
B_J=1+2\sum_{p\in J}|b_p|.
$$

The calculation of [§5](PROOF.md#5-bounding-the-local-losses) concerns only $j$, signs and cardinalities. It gives $g_p\le1/2$, $\sum_{p\in J}g_p\le128\cdot 2^j$, $M_J\ge1/Z_j\ge1/Z$ and $2^{-k}H_J\le M_J/4$. Also $B_J^k\le(U^2)^k=Z_j\le Z$.

For $d\le Z^9$ coprime to $Q_J$, let $S(d,a)$ be the weight $W_P$ on the specified row in the window after removing all the banned residues at $p\in J$. Then

$$
\left|S(d,a)-\frac{H}{d}M_J\right|
\le\frac{H}{d}2^{-k}H_J+B_J^kZ^{81}.
$$

Indeed [Lemma 2](PROOF.md#2-a-weighted-sieve-with-explicit-error) applies verbatim with a translated row and its length $H$ in the main term. Removing a banned class at $p$ replaces the row by a row modulo $dp^2$ in the **same** window and takes the factor $w_p$ out of its weight. The base estimate is the translated row bound of §1. All necessary moduli are at most $d(U^2)^k\le Z^{10}$. Since $Z^{82}\le HM_J/(4d)$ we get

$$
HM_J/(2d)\le S(d,a)\le 2HM_J/d.
$$

## 3. The large squares

Set $R=HM_J/4\ge Z^{127}/4$. We have $S(4,1)\ge R/2$. We bound the losses from this row.

1. For a prime $U<q\le Z^4$ each banned class selects one row modulo $4q^2\le Z^9$, of mass at most $2R/q^2$. Their total is at most $2RT/U\le R/8$.
2. For $Z^4<q\le Z^{124}$ we use at most $H/q^2+2$ integers per class, at most $Z$ classes and weight at most $Z$. Summing even over integer moduli gives a bound of $Z^2(H/Z^4+2Z^{124})=3Z^{126}$. Both steps use $\sum_{m>v}1/m^2\le1/v$.
3. Now fix $y\in D\cup\{0\}$. For each **positive** candidate $u$ with a divisor $q^2$ of $u+y$ for some integer $q>Z^{124}$, choose one witness and write $u+y=q^2 r$. As $y<X+H$,

$$
0<u+y<2Z^{367}\le Z^{368},\qquad 0<r<Z^{120}.
$$

The map $u\mapsto(r,q\bmod Z^4)$ is injective for this fixed $y$. Indeed, equal first coordinates and different roots in the same residue class would give a difference at least $qZ^4\ge Z^{128}$ between the two integers, taking $q$ to be the smaller root. This exceeds the largest possible difference inside the window. Equal roots imply equal integers. So there are at most $Z^{124}$ such candidates for each $y$. As $|D|+1\le Z$, these candidates together with $D\cup F(n,D)$ occupy at most $Z^{125}+Z^{125}=2Z^{125}$ places. Their weight costs at most $2Z^{126}$.

Since $R/8+5Z^{126}<R/2$, some positive weight remains. Choose such a point $u$. It is positive because it is $1\bmod4$. At every active prime its sign is $+1$, since residue zero has been removed. For $y\in D$, opposite residues at an active prime cannot both have sign $+1$. The exceptional cases and the inactive primes are covered by the bans or step 3. The choice $y=0$ in step 3 and the zero bans ensure that no odd prime square divides $u$, hence none divides $2u$. All sums are $2\bmod4$.

At active primes the exceptional count is unchanged. At an inactive prime, $p>Y_j$ and the new count is at most $n+1\le t_j$, so the invariant holds again. Recursion gives the sequence, strictly increasing by disjointness of the ordered windows. $\square$

## 4. Sidon sets and a prescribed asymptotic

**Sidon corollary** (Lean declaration `squarefree_sums_sidon_windows`). Under the same hypotheses on the windows we can require that $a_i+a_j=a_k+a_l$ for $i\le j$ and $k\le l$ implies $i=k$ and $j=l$.

Indeed take $F(n,D)$ to contain all $\max(u+v-w,0)$ with $u,v,w\in D$. There are at most $n^3$ values. This is allowed since $n+4\le z_n$ implies $n+n^3\le z_n^{125}$. A sum of one new and one old term cannot equal an old sum. The double of the new term is larger than any other sum so far. Two new sums with a common term are compared by cancellation. $\square$

**All orders on explicit tails** ([Lean declaration `squarefree_sums_all_orders`](SquarefreeSums/Windows/Many.lean)). Under the same hypotheses on the windows, a single sequence works for every integer $i\ge0$ as follows. On indices at least $N$, two equal sums of at most $2^i$ terms must use exactly the same multiset of indices whenever

$$
i\le64\qquad\text{or}\qquad N\ge t_i=i^3\,4^i.
$$

The lengths need not be the same a priori. Repeated terms are allowed. Thus on the entire sequence we have uniqueness up to $2^{64}$ terms. For an arbitrary order $h>2^{64}$ take $i=\lceil\log_2 h\rceil$. Then dropping at most $4h^2\lceil\log_2 h\rceil^3$ initial terms suffices for uniqueness up to order $h$.

At index $n$ use $j$ as in §1 and put $b=2^j$. For a prefix set $D$ of size at most $n$, forbid the nonnegative integer solutions $u$ of equations

$$
r u=\sum_{\ell=1}^b v_\ell-\sum_{\ell=1}^b w_\ell,\qquad
1\le r\le b,\quad v_\ell,w_\ell\in D\cup\{0\}.
$$

The Lean code takes the natural-number quotient of the truncated difference by $r$, which also covers every exact solution. With at most $(n+1)^b$ totals on either side, this uses at most

$$
b(n+1)^{2b}\le 2^{j+10j2^j}\le Z_j\le Z
$$

values, using $n+1\le t_j\le 2^{5j}$. Adding $n$ still fits within $Z^{125}$. Suppose an equality violates the assertion. Cancel all common terms and take the largest remaining index $n$. Its multiplicity on one side gives $r$. As $n\ge N$, we have $i\le j$, either directly or because $t_i\le n<t_j$. Both lengths are thus at most $b$. Padding the earlier terms by zeros exhibits precisely a forbidden equation. $\square$

**Unconditional quantitative construction** ([Lean declaration `squarefree_sums_quantitative_all_orders`](SquarefreeSums/Windows/Quantitative.lean)). The preceding all-orders property can be imposed together with **all** the explicit bounds in [the first theorem](PROOF.md#result), without any input parameters or hypotheses.

Indeed, the proof of the discrete theorem only needs some $j\ge64$ with $n<t_j$ and $Z_j\le z_n$. Take $j=j(n)$ least with $j\ge64$ and $n<t_j$. Put $z_n=Z_{j(n)}$ and $x_n=n z_n^{128}$. The scales are nondecreasing, hence the windows are ordered. Their right endpoints are at most $z_n^{129}$ since $n+1\le z_n$. In particular $n<t_j$ implies $a_n<Z_j^{129}$. For $j\ge64$ we still have

$$
\log(Z_{j+1}^{129})=129\cdot32768\,L_{j+1}\log 2<2^{24}L_j
$$

by $L_{j+1}\le4L_j$ and $\log2<3/4$. Thus for $t_j\le n<t_{j+1}$ the estimate $L_j\le4\sqrt{n/\log n}$ gives $a_n<\exp(2^{26}\sqrt{n/\log n})$. In particular the sequence eventually lies below $c^n$ for each $c>1$. For $Z_j^{129}\le X<Z_{j+1}^{129}$, we have $A(X)\ge t_j$ and $\log\log X\le3j$ since $2^{24}L_j\le2^{3j}$. Consequently $(\log X)^2\log\log X\le 2^{50}A(X)$. $\square$

**Asymptotic consequence** (ordinary mathematical proof). Fix any real $C>367\cdot2^{19}$ and write $f(t)=\exp(C\sqrt{t/\log t})$ for $t>1$. There is an infinite Sidon sequence with all pair sums squarefree, including doubles, such that

$$
a_n=f(n)+O(f(n)^{128/367}),\qquad
\frac{a_{n+1}-a_n}{a_n}\sim\frac{C}{2\sqrt{n\log n}}.
$$

In particular its counting function satisfies

$$
A(X)=|\{i:a_i<X\}|\sim \frac{2}{C^2}(\log X)^2\log\log X.
$$

To see this, for $n\ge N$ put $x_n=\lfloor f(n)\rfloor$ and $z_n=\lceil(2f(n))^{1/367}\rceil$. The strict bound on $C$ gives the required exponential lower bound on $z_n$. It eventually dominates all polynomials and $z_n^{128}=O(f(n)^{128/367})$. Hence $x_n+z_n^{128}\le2f(n)\le z_n^{367}$ for large $n$. Since

$$
(\log f)'(t)=\frac{C(1-1/\log t)}{2\sqrt{t\log t}},
$$

the mean value theorem gives $f(n+1)-f(n)\sim Cf(n)/(2\sqrt{n\log n})$. This dominates the window length, so the windows are ordered for large $n$. For $n<N$ use $z_n=z_N$ and $x_n=nz_N^{128}$. We can choose $N$ so large that $Nz_N^{128}\le x_N$, and the growth requirement at all earlier indices where it applies follows from monotonicity of $t/\log t$ for $t\ge 2^{146}$. Also $z_N\ge N+N^3$. This fills the prefix without shifting any index in the tail.

Apply the Sidon corollary, or the all-orders choice rule above. The window error is negligible even relative to the predicted gap, giving both asymptotic formulas for the sequence. For $m=A(X)$ large we have $a_{m-1}<X\le a_m$, so $\log X\sim C\sqrt{m/\log m}$. Taking logarithms gives $\log m\sim2\log\log X$ and substitution yields the counting formula. $\square$

## Scope and attribution

[The earlier bibliography](PROOF.md#prior-work-and-scope) includes the finite construction of Konyagin and the infinite-sequence work of van Doorn and Tao, Hu and [Yongxian Zhang, 1 December 2026](https://zenodo.org/records/24711180). Zhang already proved the all-scale order of growth for one infinite set, using shared orientations and a sieve with prior terms. That fact was missed in the first bibliography and has been corrected. Here the additional assertions for review concern prescribed short windows, adaptive exclusions the Sidon condition and the simultaneous higher-order conclusion. We make no priority claim. Neither optimality nor the question of polynomial growth is settled by these results.

The window theorem, Sidon corollary, explicit all-orders property and unconditional quantitative construction, including the sieve estimates, are proved in [Lean](SquarefreeSums/Windows). The real-variable asymptotic consequence is given here in prose only. The submitting account directed the project and authorized publication. OpenAI Codex developed this argument, wrote the exposition and Lean sources, and ran the self-checks. See [reproduction instructions and disclosure](README.md#reproduce).
