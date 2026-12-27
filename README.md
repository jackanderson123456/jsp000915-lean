# An infinite sequence with squarefree sums at the finite construction scale

**27 December 2026 · JSP-000915 · Erdős problem 1103**

[Mathematical proof](PROOF.md) · [Lean statements and proofs](SquarefreeSums.lean) · [Axiom audit](Audit.lean) · [Official catalog](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0901-1000.md#JSP-000915)

There is a strictly increasing sequence of positive integers $a_0,a_1,\ldots$ such that **every** $a_i+a_j$ is squarefree, even when $i=j$. All terms are squarefree and congruent to $1$ modulo $4$. The same sequence satisfies

$$
a_n < \exp\left(2^{26}\sqrt{n/\log n}\right) \qquad (n\ge 2^{146})
$$

and, for every sufficiently large integer $x$,

$$
\left|\{a_n : a_n < x\}\right| \ge 2^{-50}(\log x)^2\log\log x.
$$

Here $\log$ is natural. The constants make the proof explicit and are very far from optimized. The proof is an existence argument. It does not give a practical algorithm for computing the sequence.

This realizes the infinite-sequence bound discussed in [van Doorn and Tao, §1.3, pp. 4–5](https://arxiv.org/pdf/2512.01087v2#page=4). In particular one sequence eventually beats every geometric growth rate $c^n$, $c>1$. This answers the question about the necessity of exponential growth on [p. 179 of Erdős's 1981 article](https://users.renyi.hu/~p_erdos/1981-33.pdf#page=9), for which the qualitative answer was already known. **The optimal growth rate and the possibility of polynomial growth remain unresolved here.**

**Earlier proof of the same bound.** [Yongxian Zhang, *One infinite set with squarefree pairwise sums at the Konyagin scale*, 1 December 2026](https://zenodo.org/records/24711180), already gives the all-scale theorem, including the diagonal. That preprint was missing from the first bibliography here. The overlap includes a common orientation and control of prior terms. This project supplies an explicit proof and its Lean 4 implementation. No priority for the mathematical rate is claimed.

## Prescribed windows and Sidon sets

The [additional proof](WINDOWS.md) lets us place one term in **every** prescribed ordered window $[x_n,x_n+z_n^{128})$ with $x_n+z_n^{128}\le z_n^{367}$, for $z_n$ above the explicit size bounds in the [Lean theorem](SquarefreeSums/Windows/Theorem.lean). We may also forbid values based on the entire previously selected set. The [Sidon corollary](SquarefreeSums/Windows/Sidon.lean) makes distinct unordered index pairs have distinct sums, still squarefree even on the diagonal.

The [all-orders version](SquarefreeSums/Windows/Many.lean) gives unique multiset sums of at most $2^i$ terms for indices at least $i^3 4^i$, and on the entire sequence when $i\le64$. The [unconditional quantitative theorem](SquarefreeSums/Windows/Quantitative.lean) imposes these conclusions **simultaneously** on the same sequence with both growth estimates displayed above.

For instance, writing $f(n)=\exp(C\sqrt{n/\log n})$ for any fixed $C>367\cdot2^{19}$, we can attain $a_n=f(n)+O(f(n)^{128/367})$ and obtain an asymptotic formula for the gaps. See [§4](WINDOWS.md#4-sidon-sets-and-a-prescribed-asymptotic). All these discrete conclusions are formalized. The deduction by real-variable calculus is in prose.

## Why the infinite construction works

At each small odd prime, randomly orient every pair of opposite nonzero residues modulo the prime square. A second-moment argument gives a single table of signs that works at every stage, including on all progressions used by the sieve. Once a prime is active, new terms take only residues of positive sign. Old terms from before activation can have either sign. A bound on their number lets us pay for the exceptional residues inside the sieve. We then extend nested sets and enumerate their union.

## Reproduce

Use [elan](https://github.com/leanprover/elan) with Lean `4.31.0` as specified by [lean-toolchain](lean-toolchain). [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) pin Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` and record its transitive dependencies. For a particular submission replace `FULL_COMMIT_SHA` by the full commit in its proof record.

```sh
git clone https://github.com/jackanderson123456/jsp000915-lean.git
cd jsp000915-lean
git checkout --detach FULL_COMMIT_SHA
lean --version
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker --fresh --verbose Audit
```

The cache step supplies prebuilt dependency artifacts. The project itself builds from source. The first two target declarations are in the root namespace in [SquarefreeSums.lean](SquarefreeSums.lean). The theorem statements are proved in place. [Audit.lean](Audit.lean) imports the result, displays the declarations and counting definition, and runs `#print axioms` on the six main declarations and selected intermediate steps. The four additional declarations are linked above. Expected dependencies of the main results are

```text
'squarefree_sums_quantitative' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_1103_subexponential' depends on axioms: [propext, Classical.choice, Quot.sound]
'squarefree_sums_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'squarefree_sums_sidon_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'squarefree_sums_all_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
'squarefree_sums_quantitative_all_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof map

| Step | Lean files under [SquarefreeSums](SquarefreeSums) |
| --- | --- |
| Opposite signs, periodic cancellation and finite coins | [Signs](SquarefreeSums/Signs.lean), [Periods](SquarefreeSums/Periods.lean), [Coins](SquarefreeSums/Coins.lean) |
| Second moments and one sign table for all stages | [Moment](SquarefreeSums/Moment.lean), [Selection](SquarefreeSums/Selection.lean) |
| Progression estimates and truncated weighted sieve | [Weights](SquarefreeSums/Weights.lean), [Residues](SquarefreeSums/Residues.lean), [Inclusion](SquarefreeSums/Inclusion.lean), [Bounds](SquarefreeSums/Bounds.lean) |
| Larger prime squares and a fresh point | [Tail](SquarefreeSums/Tail.lean), [Avoid](SquarefreeSums/Avoid.lean) |
| Prime counts, scales and exceptions | [PrimeCount](SquarefreeSums/PrimeCount.lean), [Scales](SquarefreeSums/Scales.lean), [History](SquarefreeSums/History.lean), [Risk](SquarefreeSums/Risk.lean), [Budget](SquarefreeSums/Budget.lean) |
| Nested construction and estimates for all large indices | [Extension](SquarefreeSums/Extension.lean), [Infinite](SquarefreeSums/Infinite.lean), [Growth](SquarefreeSums/Growth.lean) |
| Translated progressions and a common orientation | [Row](SquarefreeSums/Windows/Row.lean), [Cost](SquarefreeSums/Windows/Cost.lean), [Common](SquarefreeSums/Windows/Common.lean) |
| Sieve in short windows and square divisors beyond the cutoff | [Weights](SquarefreeSums/Windows/Weights.lean), [Sieve](SquarefreeSums/Windows/Sieve.lean), [Avoid](SquarefreeSums/Windows/Avoid.lean), [Large](SquarefreeSums/Windows/Large.lean) |
| Recursive selection and Sidon sets | [Step](SquarefreeSums/Windows/Step.lean), [Path](SquarefreeSums/Windows/Path.lean), [Theorem](SquarefreeSums/Windows/Theorem.lean), [Sidon](SquarefreeSums/Windows/Sidon.lean) |
| Simultaneous uniqueness of sums on tails and unconditional construction | [Many](SquarefreeSums/Windows/Many.lean), [Quantitative](SquarefreeSums/Windows/Quantitative.lean) |

## Prior work and contributions

See [the references and comparison](PROOF.md#prior-work-and-scope). The finite scale is due to S. V. Konyagin. Wouter van Doorn and Terence Tao obtained a subexponential infinite sequence and indicated the stronger scale established here. Xiyu Hu later reported a logarithmic-square bound and a partial Lean development. Yongxian Zhang gave the all-scale result on 1 December 2026. This project uses no external proof as a black box outside Lean and Mathlib.

GitHub user **jackanderson123456** directed the research and authorized the submission. **OpenAI Codex** derived the version of the argument presented here, wrote the exposition and Lean code, and performed the computational checks. This is an AI-generated contribution. Independent human review, priority and prize eligibility are separate from the Lean checks.
