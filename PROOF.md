# An infinite sequence with squarefree pairwise sums

**27 December 2026** · [Project and contributions](README.md) · [Theorem statements](SquarefreeSums.lean)

## Result

Write $A(x)=|A\cap[0,x)|$ and take all logarithms to base $e$.

**Theorem.** There exists an infinite set $A$ of positive integers, all congruent to $1$ modulo $4$, with $A+A$ contained in the squarefree integers, such that

$$
A(x)\ge 2^{-50}(\log x)^2\log\log x
$$

for every sufficiently large integer $x$. In increasing order, starting with $a_0$, its elements satisfy

$$
a_n < \exp\left(2^{26}\sqrt{n/\log n}\right) \qquad (n\ge 2^{146}).
$$

In particular, for each real $c>1$, eventually $a_n<c^n$. The same sequence works for every $c$. The diagonal sums $2a_i$ are included, so each $a_i$ is itself squarefree.

**Prior result.** [Yongxian Zhang, *One infinite set with squarefree pairwise sums at the Konyagin scale*, 1 December 2026](https://zenodo.org/records/24711180), states and proves this growth order for a single infinite set. See the theorem and §§1–3 of the archived proof. We give explicit parameters and an implementation in Lean 4. See [the comparison](#prior-work-and-scope).

The issue in passing from a single large finite set to an infinite one is compatibility. At a prime square we can forbid one residue from every opposite pair, but an orientation chosen later may disagree with earlier terms. We use one table of signs at all scales and keep track of the terms chosen before a prime became active. We only need to forbid the negatives of these exceptional terms in addition to the sign restriction. This makes a truncated sieve effective uniformly over the history of the construction.

## 1. A common choice of signs

For each odd prime $p$ and each unordered pair of opposite nonzero residues modulo $p^2$, give one member sign $+1$ and the other $-1$, choosing the orientation by a fair bit. Use distinct bits for distinct pairs and primes. Give zero sign $0$. Write $\xi_p(x)$ for the resulting sign, extended periodically to integers. For finite sets $s$ of such primes put

$$
Q_s=\prod_{p\in s}p^2,\qquad
\chi_s(x)=\prod_{p\in s}\xi_p(x),\qquad
W_s(x)=\prod_{p\in s}(1+\xi_p(x)).
$$

Fix $Z\ge 2$ integral, $X=Z^{128}$, and a finite prime set $P$ with $2^{|P|}\le Z$. Write $R(X;d,a)$ for the integers $0\le x<X$ congruent to $a$ modulo $d$, with $0\le a<d$. Call the table good at $(P,Z)$ if, for all nonempty $s\subseteq P$ and all such rows with $0<d<Z^{12}$ and $\gcd(d,Q_s)=1$,

$$
\left|\sum_{x\in R(X;d,a)}\chi_s(x)\right|\le Z^{80}. \tag{1}
$$

**Lemma 1.** Given any sequence of these pairs $(P_m,Z_m)$ with $Z_m\ge 2^{m+1}$ for $m\ge0$, a single table is good at every pair.

**Proof.** Work initially with a finite collection of stages, averaging over the finitely many bits involved. For a row in (1), every complete interval of length $dQ_s$ gives sum zero. Indeed the Chinese remainder theorem (CRT) gives each tuple of residues modulo the prime squares exactly once on the row in this interval, and the local signs sum to zero. By periodicity it suffices to sum over $R(r;d,a)$, where $r$ is the remainder of $X$ modulo $dQ_s$.

On squaring, the expectation of $\chi_s(x)\chi_s(y)$ vanishes unless $y\equiv\pm x\bmod p^2$ for every $p\in s$. If a factor vanishes this is immediate. Otherwise, at a prime where the condition fails one can toggle the bit used by $x$ without changing the factor at $y$. For fixed $x$ there are at most $2^{|s|}$ possible $y$ in the remaining row, by CRT and $r<dQ_s$. As every surviving product has absolute value at most one, the second moment is at most $X2^{|s|}\le Z^{129}$.

There are at most $Z$ choices of $s$ and at most $Z^{24}$ choices of $(d,a)$. Thus the expected sum of the squared row sums at this stage is at most $Z^{154}$. Divide that sum by $Z^{160}$ and add over the finite collection. Its expectation is at most

$$
\sum_m Z_m^{-6}\le\sum_{m\ge0}2^{-(m+1)}=1.
$$

Some assignment has total at most one. Every summand is nonnegative, so (1) holds simultaneously for these stages. Each single-stage condition is closed in the compact product of the two-point bit spaces, since it uses finitely many coordinates. The finite intersection property gives a common table. $\square$

For a good table, every $s\subseteq P$ satisfies $0\le W_s\le Z$. Expanding $W_s$ as the sum of the $\chi_u$ for $u\subseteq s$ gives, on the same rows with $\gcd(d,Q_s)=1$,

$$
\left|\sum_{x\in R(X;d,a)}W_s(x)-X/d\right|\le Z^{81}. \tag{2}
$$

The empty term has error at most one, and the expansion has at most $Z$ terms. The empty set $s$ itself is allowed in (2).

## 2. A weighted sieve with explicit error

Give each odd prime $p$ a set $b_p\subseteq[0,p^2)$ of forbidden integer residues. For a finite set $F$ of odd primes, let $S(s,F;d,a)$ be the sum of $W_s$ on $R(X;d,a)$ after discarding points forbidden at any $p\in F$. Define

$$
w_p(r)=
\begin{cases}
1+\xi_p(r)&p\in s,\\
1&p\notin s,
\end{cases}
\qquad
g_p=p^{-2}\sum_{r\in b_p}w_p(r).
$$

The full local weight sums to $p^2$, so $0\le g_p\le1$. Put

$$
M_F=\prod_{p\in F}(1-g_p),\quad
H_F=\prod_{p\in F}(1+2g_p),\quad
B_F=1+2\sum_{p\in F}|b_p|.
$$

**Lemma 2.** Let $s\subseteq P$ with a good table, $\gcd(d,Q_s Q_F)=1$, $p^2\le V$ on $F$, $V\ge1$, and $dV^k<Z^{12}$ for an integer $k\ge0$. Then

$$
\left|S(s,F;d,a)-\frac Xd M_F\right|
\le \frac Xd\,2^{-k}H_F+B_F^k Z^{81}. \tag{3}
$$

**Proof.** Induct on the size of $F$, allowing all depths $k$. For $F$ empty use (2). For $k=0$ use $0\le S\le X/d+Z^{81}$, $0\le M_F\le1$, and $H_F\ge1$.

Otherwise choose $p\in F$ and write $G=F\setminus\{p\}$. For $r\in b_p$ let $a_r$ be the CRT combination of $a$ modulo $d$ and $r$ modulo $p^2$. Splitting off the forbidden fibers gives

$$
S(s,F;d,a)=S(s,G;d,a)-
\sum_{r\in b_p}w_p(r)\,S(s\setminus\{p\},G;dp^2,a_r).
$$

The second group of rows can use depth $k-1$ as $dp^2 V^{k-1}\le dV^k$. The remaining coprimality conditions hold, and the local weights at all primes in $G$ are unchanged. The main terms combine to $(X/d)(1-g_p)M_G$. The errors proportional to $X/d$ sum to at most $(X/d)2^{-k}(1+2g_p)H_G$. The other errors, divided by $Z^{81}$, are at most

$$
B_G^k+2|b_p|B_G^{k-1}\le (B_G+2|b_p|)^k=B_F^k.
$$

This proves (3). $\square$

Crucially, the good-table condition only concerns rows and sign products. Thus (3) applies even when the forbidden sets have been chosen **after** seeing the signs and the previously selected points.

## 3. Finding a fresh point

Take $F$ to consist of the odd primes up to $U$, with $P\subseteq F$, and apply the sieve with $s=P$. Suppose $Z\ge256$, $U\ge1$, $|b_q|\le T\le Z$ at all odd primes and $16T\le U$. Suppose also that

$$
M_F\ge Z^{-1},\quad 2^{-k}H_F\le M_F/4,\quad
(U^2)^k\le Z,\quad B_F^k\le Z. \tag{4}
$$

For each $d\le Z^9$ coprime to $Q_F$, (3) with $V=U^2$ gives

$$
\frac{XM_F}{2d}\le S(P,F;d,a)\le \frac{2XM_F}{d}. \tag{5}
$$

Indeed $dV^k\le Z^{10}<Z^{12}$ and $Z^{82}\le XM_F/(4d)$.

**Lemma 3.** Under these conditions, for any set $D$ of size at most $Z$, there exists $x\notin D$, $0\le x<X$, $x\equiv1\bmod4$, with $W_P(x)>0$, avoiding all the forbidden residues at odd primes up to $Z^{65}$.

**Proof.** Put $R=XM_F/4\ge Z^{127}/4$. The row $1\bmod 4$ after sieving by $F$ has mass at least $R/2$. Remove three types of points, bounding the weight lost by addition even if there are overlaps.

* If $U<q\le Z^4$ is prime, each forbidden residue gives one row modulo $4q^2$ by CRT. Its mass after the same sieve is at most $2R/q^2$ by (5), since $4q^2\le Z^9$. The total loss here is at most $2RT/U\le R/8$.
* For $Z^4<q\le Z^{65}$, each residue has at most $X/q^2+1$ representatives before any restrictions. As the weight is at most $Z$, the loss is at most $Z^2(X/Z^4+Z^{65})=Z^{126}+Z^{67}$. Both estimates use $\sum_{m>v}m^{-2}\le1/v$ for positive integers $v$, by telescoping.
* The points of $D$ weigh at most $Z^2$ in total.

The last two losses together are at most $3Z^{126}<3R/8$. Thus positive mass survives. $\square$

## 4. Parameters and the old terms

At integer stage $j\ge64$ use the following values. Subscripts are omitted when the stage is clear.

$$
L=j2^j,\qquad Y=jL,\qquad t=jL^2,\qquad T=t+1,
$$

$$
U=2^{8j},\qquad k=2048\cdot2^j,\qquad
Z=2^{32768 L},\qquad X=Z^{128}=2^{2^{22}L}.
$$

Let $P$ be the active odd primes $p\le Y$, and $F$ the odd primes $p\le U$. We want $t$ points below $X$. Note the identities $Y^2=jt$ and $t=jY2^j$.

For any set of primes in $[2^j,N]$ its cardinality $h$ satisfies $jh\le2N$. This follows by comparing $2^{jh}$ to the product of all primes up to $N$, which is at most $4^N$ by the elementary primorial bound (`primorial_le_four_pow` in Mathlib). Counting the primes below $2^j$ trivially gives $|P|\le 2^j+2Y/j\le3L$. Also,

$$
jY\sum_{\substack{p>Y\\p\ \mathrm{prime}}}p^{-2}\le8. \tag{6}
$$

In the interval $(2^rY,2^{r+1}Y]$ there are at most $4\cdot 2^rY/j$ such primes, so the corresponding contribution on the left is at most $4/2^r$. Only finite subsums are needed.

Thus $2^{|P|}\le Z$, and Lemma 1, indexed by $m=j-64$, lets us fix a single good table for all stages. The elementary bounds $Y\le2^{3j}$ and $t\le2^{5j}$ give $P\subseteq F$, $16T\le U$ and $T\le Z$. Whenever $|b_p|\le T$, we have $B_F\le1+2UT\le U^2$ and $(U^2)^k=Z$. This supplies the size conditions in Lemma 3 and the last two bounds in (4).

At any point let $D$ be the finite set constructed so far. It contains at most $t$ points, all below $X$ and congruent to $1\bmod4$, and $D+D$ consists of squarefree integers. For each odd prime $p$ write

$$
E_p=\{y\in D:\xi_p(y)\ne1\},\qquad e_p=|E_p|.
$$

Maintain the following invariant for every odd prime, including those outside $F$.

> Either $e_p=0$ or some $i\ge64$ satisfies $Y_i<p$ and $e_p\le t_i$.

The empty set satisfies this. The invariant contains no current stage parameter, so it survives moving to a larger stage. At the current stage choose forbidden residues as follows, with each negative reduced modulo $p^2$.

$$
b_p=\{0\}\ \cup\
\begin{cases}
\{-y\bmod p^2:y\in E_p\}&p\le Y,\\
\{-y\bmod p^2:y\in D\}&p>Y.
\end{cases}
$$

In particular $|b_p|\le T$. For active primes, two points of sign $+1$ cannot have opposite residues. This explains why only $E_p$ is needed there.

## 5. Bounding the local losses

The invariant implies $64e_p\le p^2$ since $i t_i=Y_i^2$. It also gives the stronger estimate

$$
je_p\le5p^2 \qquad(p\ge2^j). \tag{7}
$$

Indeed in the nonzero case take a witnessing $i$. If $j\le5i$ use $je_p\le5i t_i$. Otherwise $e_p\le2^{5i}\le p$ and $j\le p$.

For $p>Y$ we have $64t\le Y^2<p^2$. Consequently at any odd prime, $|b_p|\le1+p^2/64\le p^2/4$, and the shares $g_p$ for $s=P$ satisfy $g_p\le 2|b_p|/p^2\le1/2$. We estimate the sum over $F$ in three ranges.

* Below $2^j$ use the trivial bound $2^j$ for the sum.
* For $2^j\le p\le Y$ we have $j|b_p|\le j+je_p\le6p^2$ by (7). Hence $g_p\le12/j$. The sum is at most $36\cdot2^j$ by the bound on $|P|$.
* For $p>Y$ use $g_p\le4t/p^2$. By (6) the sum is at most $32t/(jY)=32\cdot2^j$.

It follows that $\sum_{p\in F}g_p\le128\cdot2^j$. Thus

$$
H_F\le\exp\left(2\sum_{p\in F}g_p\right)
\le 2^{512\cdot2^j}\le Z.
$$

Since $(1-g)(1+2g)\ge1$ for $0\le g\le1/2$, we have $M_F H_F\ge1$. This gives $M_F\ge1/Z$. Finally $4H_F^2\le2^k$, so $2^{-k}H_F\le M_F/4$. This completes (4).

## 6. Extension and passage to the limit

If $|D|<t$, Lemma 3 gives a fresh $x$. It is positive because it is $1\bmod4$. At every active prime its sign is $+1$, since the weight is positive and residue zero was forbidden.

For $y\in D$ and an odd prime $p\le Z^{65}$, the sum $x+y$ cannot be divisible by $p^2$. For inactive $p$, or active $p$ with $y\in E_p$, this follows from the forbidden residues. For the remaining primes $x$ and $y$ both have sign $+1$. Also $p^2\nmid2x$, as $p$ is odd and $p^2\nmid x$. All these sums are $2\bmod4$, and each is positive and less than $2X\le Z^{130}$, excluding every larger prime square. Thus the enlarged set has squarefree sums, including the diagonal.

At active primes the exceptional set does not change. At inactive primes, the new exceptional count is at most $t$ and $p>Y$, so the current $j$ witnesses the invariant. We can therefore repeat until $|D|=t$.

Starting empty at $j=64$ and retaining every earlier point when we change stages yields nested finite sets $D_j$ of sizes $t_j$ below $X_j$. Their union $A$ is infinite. Any two of its elements occur together in a finite stage, and thus $A+A$ consists of squarefree integers. Enumerate $A$ in increasing order only now. Later points may fall below earlier ones, but

$$
n<t_j\quad\Longrightarrow\quad a_n<X_j.
$$

For $n\ge t_{64}=2^{146}$ choose $j$ with $t_j\le n<t_{j+1}$. Since $L_{j+1}\le4L_j$,

$$
\log a_n<\log X_{j+1}\le2^{24}L_j,\qquad
\log n\le5(j+1)\log2\le10j.
$$

As $n\ge jL_j^2$, we get $L_j\le4\sqrt{n/\log n}$. The index bound follows. Its exponent divided by $n$ tends to zero, giving the assertion for every $c>1$.

For $x\ge X_{64}$, instead take $X_j\le x<X_{j+1}$. Now $A(x)\ge t_j$, $\log x\le2^{24}L_j$ and $\log\log x\le3j$ because $2^{24}L_j\le2^{3j}$. Hence

$$
(\log x)^2\log\log x\le 3\cdot2^{48}jL_j^2\le2^{50}A(x).
$$

This proves the theorem. $\square$

## Prior work and scope

* P. Erdős, [*Some problems and results on additive and multiplicative number theory*](https://users.renyi.hu/~p_erdos/1981-33.pdf#page=9), 1981, p. 179, paragraph on squarefree sums. Erdős gives exponential growth as a benchmark and asks whether growth that fast is necessary. He separately expresses doubt about polynomial growth. See also [Erdős problem 1103](https://www.erdosproblems.com/1103).
* S. V. Konyagin, [*Problems on the set of squarefree numbers*](https://doi.org/10.1070/IM2004v068n03ABEH000486), Izvestiya Mathematics 68 (2004), 493–520. The finite construction attains order at least $(\log N)^2\log\log N$ for sets inside $[1,N]$. Choosing such sets independently does not itself yield one infinite sequence with this bound at all large scales.
* W. van Doorn and T. Tao, [*Growth rates of sequences governed by the squarefree properties of its translates*](https://arxiv.org/abs/2512.01087), [v2, §1.3, pp. 4–5](https://arxiv.org/pdf/2512.01087v2#page=4). They already obtain subexponential growth, $\exp(O(n/\log n))$, with details in [v1](https://arxiv.org/pdf/2512.01087v1). They suggest the stronger infinite-sequence scale established above.
* Xiyu Hu, [*A logarithmic-square construction for squarefree pairwise sums*](https://github.com/hxypqr/squarefree-pairwise-sums/tree/128c7292b137087604ce229a9e951e7c2dd78378), July 2026, reports an infinite set with $A(x)\gg(\log x)^2$ and describes a partial Lean formalization. The argument above includes the additional $\log\log x$ factor and proves its own sieve estimates in Lean.
* [Yongxian Zhang, *One infinite set with squarefree pairwise sums at the Konyagin scale*, 1 December 2026](https://zenodo.org/records/24711180), [DOI 10.5281/zenodo.24711180](https://doi.org/10.5281/zenodo.24711180). This earlier preprint gives the same order at all scales. It also uses a common orientation, estimates in progressions, and a sieve accounting for earlier blocks. It was omitted from the initial bibliography. Here the proof controls products of signs on coprime rows, then removes a sign factor when the corresponding prime is placed in the modulus. The precise constants and all steps through the enumeration are checked in Lean. We make no mathematical priority claim for this rate or the shared ideas.
* The [finite extension work by Svyable](https://github.com/Svyable/erdos-1103/tree/d70fac28094df2815fd0a3d6df5ac1c2dc411f26) discusses obstacles to a uniform next-term gap depending only on the number of terms. Our nested sets need no such gap estimate.

The theorem answers the exponential necessity question negatively and proves the suggested quantitative construction. It gives neither a sharp lower bound for every possible sequence nor a resolution of the polynomial-growth question. No assertion of priority, external verification or prize eligibility is made.
