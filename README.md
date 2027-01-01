# Asymptotically Optimal Choosability for $K_t$-Minor-Free Graphs

**Daniel Carter, Luke Postle, Sang-il Oum, David R. Wood and Youngho Yoo**

[**Read the paper (PDF)**](main.pdf) · [Proof guide](PROOF-GUIDE.md) · [Lean proofs by theorem and lemma](docs/RESULTS.md)

Every $K_t$-minor-free graph is $(2+o(1))t$-choosable and hence $(2+o(1))t$-colourable. If the graph also contains no $K_s$ subgraph for a fixed integer $s\geqslant 3$, then $(1+o(1))t$ colours per list suffice. Both leading constants are optimal for choosability.

## Main statements

Write $\mathrm{had}(G)$ for the largest order of a complete minor of $G$. The first two theorems use $\mathrm{had}(G)\leqslant t$, which excludes a $K_{t+1}$ minor. The bounds hold uniformly over all finite simple graphs satisfying the hypotheses.

| Paper | Lean declaration | Result |
| --- | --- | --- |
| Theorem 1 | [`AHC.main`](AsymptoticHadwiger/MainTheorems.lean#L11) | $\chi(G)\leqslant\chi_\ell(G)\leqslant(2+o(1))t$ |
| Theorem 2 | [`AHC.boundedClique`](AsymptoticHadwiger/ColouringTheorems.lean#L15) | $\chi_\ell(G)\leqslant(1+o(1))t$ when $G$ has no $K_s$ subgraph for fixed $s\geqslant 3$ |
| Theorem 3 | [`AHC.weighted`](AsymptoticHadwiger/MainTheorems.lean#L7) | A fractional cover of total mass at most $t+o(t)$ and the corresponding weight inequality, with the prescribed clique and exclusions |
| Theorem 4 | [`AHC.transfer`](AsymptoticHadwiger/ColouringTheorems.lean#L19) | The local weight inequality implies $\chi_\ell(G)\leqslant(\lambda+o(1))t$ for graphs of arbitrary order with $\mathrm{had}(G)\leqslant t$ |
| Equation (17.6) | [`AHC.explicit_colour`](AsymptoticHadwiger/ExplicitError.lean) | $\chi(G)\leqslant\chi_\ell(G)\leqslant(2+2/(\log^{(6)}t)^{1/1000})t$ for all sufficiently large $t$ with $\mathrm{had}(G)\leqslant t$ |

The [formal statements](AsymptoticHadwiger/Statements.lean) give the quantifiers and the [weighted hypotheses](AsymptoticHadwiger/Weighted.lean) specify the exclusions. Theorem 1 follows from Theorems 3 and 4. Theorem 2 uses the same colouring rounds with a Ramsey argument in place of the weight inequality.

## Build and verify

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root run

```sh
lake exe cache get
bash verify.sh
```

The [verification script](verify.sh) builds the library, runs [the axiom audit](Audit.lean) and replays the project with `leanchecker`. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and Mathlib to v4.32.1. Mathlib is the only direct package dependency.

The recorded [build](verification/build.txt), [axiom audit](verification/audit.txt) and [kernel replay](verification/replay.txt) passed. The audit checked 5,595 theorem declarations, including generated lemmas, and allowed only `propext`, `Classical.choice` and `Quot.sound`. The replay covered all 818 project modules.

## Relation to the manuscript

The [result index](docs/RESULTS.md) covers Theorems 1–4 and Lemmas 5–31. The [declaration checks](verification/index.txt) list the axioms used by the first Lean declaration for each result. The [proof of (17.6)](PROOF-GUIDE.md#the-explicit-error-bound) gives an explicit error term in Theorem 1. The [proof guide](PROOF-GUIDE.md) includes the two Lean statements printed in Appendix C and explains where the formal proofs differ from the paper.

In Lemma 27, the paper and Lean both use the chordal partition of van den Heuvel, Ossona de Mendez, Quiroz, Rabinovich and Siebertz and a separator argument of Conroy and Filtser. Lemma 28 then uses independent coin tosses to select the parts. The [proof guide](PROOF-GUIDE.md#local-partitions) gives the construction and references.

The [publication record](PUBLICATION.json) identifies the PDF and Lean sources. The [manuscript correspondence](MANUSCRIPT-CORRESPONDENCE.json) gives the page and Lean reference for each result. [Verification status](VERIFICATION-STATUS.json) records the checks. To check the [file hashes](SOURCE-MANIFEST.json) and the recorded results with Python 3, run `python3 scripts/check.py`.

## Authorship and licence

Following the authors’ instructions, ChatGPT 6.3 Astra found the proof and produced the Lean verification. The authors substantially revised this pre-release manuscript. See the statement on page 1 of the paper.

[Citation metadata](CITATION.cff) · [Source provenance](PROVENANCE.json) · [Licence notice](LICENSE-NOTICE.md)
