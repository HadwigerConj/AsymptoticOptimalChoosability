# Proof guide

[Asymptotically Optimal Choosability for $K_t$-Minor-Free Graphs](main.pdf)

Daniel Carter, Luke Postle, Sang-il Oum, David R. Wood and Youngho Yoo

**Lean verifies Theorems 1–4, Lemmas 5–31 and the explicit bound (17.6).** The [result index](docs/RESULTS.md) maps all 31 numbered statements to Lean declarations.

[Build and verify the project](README.md#build-and-verify)

## Inspect a result

The [formal statements](AsymptoticHadwiger/Statements.lean) are propositions in the namespace `AHC.Goals`. To check the proofs against these statements and see which axioms each proof uses, open a Lean file in the project and enter the following code.

```lean
import AsymptoticHadwiger

example : AHC.Goals.main := AHC.main
example : AHC.Goals.boundedClique := AHC.boundedClique
example : AHC.Goals.weighted := AHC.weighted
example : AHC.Goals.transfer := AHC.transfer
example : AHC.Goals.explicitError := AHC.explicitError

#print axioms AHC.main
#print axioms AHC.boundedClique
#print axioms AHC.weighted
#print axioms AHC.transfer
#print axioms AHC.explicit_colour
```

<details>
<summary>Theorems 1 and 2 as printed in Appendix C</summary>

Copy this block into a separate Lean file. The last line of each theorem supplies its proof from the project.

```lean
import AsymptoticHadwiger
open AHC Filter

theorem theorem1 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        HadAtMost G t →
          G.chromaticNumber ≤ listChromatic G ∧
          (listChromatic G : ℝ) ≤ (2 + ε) * t :=
  AHC.main

theorem theorem2 :
    ∀ s : ℕ, 3 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        HadAtMost G t → G.CliqueFree s →
          (listChromatic G : ℝ) ≤ (1 + ε) * t :=
  AHC.boundedClique
```

</details>

## How the formal proofs fit together

[Theorem 1](AsymptoticHadwiger/MainTheorems.lean) follows by applying Theorem 4 to the covering assertion of Theorem 3. [Theorems 2 and 4](AsymptoticHadwiger/ColouringTheorems.lean) use the same schedule and colouring rounds. They differ in how they choose an independent set for each colour within each cell. Theorem 2 uses the Ramsey argument in Lemma 30. Theorem 4 uses the weighted hypothesis in its statement.

### The weighted theorem

[Finite duality](AsymptoticHadwiger/CoverDuality.lean) and the [comparison of extremal states](AsymptoticHadwiger/StateReduction.lean) reduce both assertions of Theorem 3 to the [bound on the value of an extremal state](AsymptoticHadwiger/ExtremalTheorem.lean). The comparison keeps the multiplicities of the exclusions.

The proof constructs the classes and representative labels of Section 4 and the two domains of Section 6. Among the minimum paths in the smaller domain, it [chooses one of least total weight](AsymptoticHadwiger/MinimumFrame.lean). Replacing an end within its class preserves the weight and profile. The choice of the ends and the partition outside the closed neighbourhood of the odd positions give the [missed label in Lemma 13](AsymptoticHadwiger/ChooseFreeEnd.lean). The [row tests](AsymptoticHadwiger/TestEndPairs.lean) for the retained families give [inequality (6.2)](AsymptoticHadwiger/DemandAtEnd.lean).

If every usable piece satisfied (8.1), the ordering argument of Section 11 would give a contradiction. Hence some usable piece violates (8.1). The proof constructs the return path $Q$ and derives the [gain estimates](AsymptoticHadwiger/PairTests.lean) of Section 8 on the original scale of the rounded weights. In Sections 6–11 the paper divides the rounded weights by the weight of the chosen end. The [six inequalities of Lemma 17](AsymptoticHadwiger/Gains.lean) hold in Lean for every $\delta>0$ under the other hypotheses. The paper assumes $\delta\leqslant 1/100$ throughout this argument.

The Lean proof [chooses the lightest substitutes](AsymptoticHadwiger/ChooseLightest.lean) for (9.1), constructs the surviving rows and partitions the domain for the new path. The [second copy](AsymptoticHadwiger/SecondReplica.lean) in $\mathcal D^+$ gives the [contradiction in Section 10](AsymptoticHadwiger/ExcludePrepared.lean).

### Local distributions and levels

For Lemma 23, the paper chooses a random order of the roots and uses Hoeffding’s inequality for sampling without replacement. Lean [chooses the next root deterministically](AsymptoticHadwiger/RootOrder.lean). A [fourth-moment estimate](AsymptoticHadwiger/RootPotential.lean) controls deviations in the numbers of remaining neighbours. An [averaging argument](AsymptoticHadwiger/RootSearch.lean) balances these deviations against the weight collected in (12.5).

For [Lemma 24](AsymptoticHadwiger/LocalDistribution.lean), the paper applies the container theorem separately to each edge size and intersects the resulting containers. The Lean [container algorithm](AsymptoticHadwiger/ContainerAlgorithm.lean) adapts [Campos and Samotij, Section 3](https://doi.org/10.1007/s00493-026-00214-1) to handle all edge sizes at once.

The paper uses the $O(t\sqrt{\log t})$ average degree bound of Kostochka and Thomason. For Lemmas 25 and 26, the construction of cells in Lemma 29 and the final greedy step, Lean only needs a bound of order $t\log t$, as in [Mader’s theorem](https://doi.org/10.1007/BF01350657). An [adaptation of the contraction argument](AsymptoticHadwiger/BipartiteExcess.lean) of [Norin and Postle, Theorem 3.2](https://doi.org/10.1016/j.jctb.2021.02.001) gives both this bound and the estimate for connected sets with more than $(1+\xi)t$ neighbours. The [proof of Lemma 25](AsymptoticHadwiger/CountRecords.lean) allows up to $C't\log t$ later neighbours per vertex.

### Local partitions

[Lemma 27](AsymptoticHadwiger/LocalRegions.lean) constructs the cover proved in Appendix B. The [connected chordal partition](AsymptoticHadwiger/LocalOrder.lean) follows van den Heuvel, Ossona de Mendez, Quiroz, Rabinovich and Siebertz [Lemmas 3.2 and 4.1](https://doi.org/10.1016/j.ejc.2017.06.019). An adaptation of the separator argument of [Conroy and Filtser, Section 4](https://arxiv.org/abs/2504.00278) gives a [cover](AsymptoticHadwiger/LocalSparse.lean) in which every ball of radius $s$ lies in a set of weak diameter at most $8s$. Each vertex belongs to at most $(t+2)(4s+1)(t+1)^2(8s+1)$ sets.

[Lemma 28](AsymptoticHadwiger/LocalRegions.lean) trims these sets at distances $2R_0,4R_0,\ldots,2nR_0$, where $s=2nR_0$. The [weights of the trimmed sets](AsymptoticHadwiger/LocalCover.lean) increase geometrically with the trimming distance. In each round, [independent coin tosses](AsymptoticHadwiger/LocalPartition.lean) select sets with probabilities proportional to their weights. For each vertex, consider the first round in which a selected set meets its ball of radius $2R_0$. The vertex survives if exactly one such set is selected in that round and the set contains the vertex. A vertex with no such round is discarded. The declaration `Local.partition_bound` gives the common bound $5100R_0(\log t)/\zeta$ for the weak diameter and the radius needed to determine each part.

### Scheduling and rounding

[Lemma 29](AsymptoticHadwiger/CellPartition.lean) uses a finite family of independent coins for each possible region. The paper uses one independent uniform random variable per region. In Section 14, [$t$ prepared partial partitions](AsymptoticHadwiger/WindowPreparation.lean) suffice for each window. The project proves [Chernoff’s inequality](https://doi.org/10.1214/aoms/1177729330) for [sums of independent indicators](AsymptoticHadwiger/CoinChernoff.lean) and the [symmetric local lemma](AsymptoticHadwiger/CoinLocalLemma.lean) of [Erdős and Lovász](https://www.renyi.hu/~p_erdos/1975-34.pdf).

In Section 15, an [exponential moment bound](AsymptoticHadwiger/CoinMissed.lean) controls the weight left uncoloured in each tested set. The [local lemma](AsymptoticHadwiger/RoundSimultaneous.lean) gives the weight and list size bounds simultaneously in each round.
In Lemma 30 both proofs remove independent sets using the Ramsey bound. The paper chooses a block uniformly and retains each eligible vertex with a suitable probability. Lean assigns mass to [nested subsets of each block](AsymptoticHadwiger/Distribution.lean) by subtracting the smallest remaining marginal at each step. The [bound on the number of vertices](AsymptoticHadwiger/BoundedLocal.lean) is needed only on the selected subset.

### The explicit error bound

The [proof of (17.6)](AsymptoticHadwiger/ExplicitError.lean) uses $x=1/s$. For every sufficiently large $x$, the [weighted estimate (17.1)](AsymptoticHadwiger/ErrorWeighted.lean) holds whenever $t\geqslant E_3(x^{1000})$. The [numerical hypotheses](AsymptoticHadwiger/WeightRates.lean) of the extremal argument can be checked at a single value of $t$. This gives a common threshold for all surpluses $\kappa\geqslant x^{-10}$.

In the transfer, put $H=E_3(x^{1000})$. If $t\geqslant E_6(x^{1000})$, then $H^{1000000}\leqslant\log\log t$. Lean [bounds the parameters and their reciprocals](AsymptoticHadwiger/ErrorSize.lean) by powers of $H$. The resulting [estimates](AsymptoticHadwiger/ErrorBudget.lean) apply simultaneously to the [levels](AsymptoticHadwiger/ErrorLevels.lean), [local distributions](AsymptoticHadwiger/ErrorSupply.lean) and [colouring rounds](AsymptoticHadwiger/ErrorRounding.lean). The [choice of $x$](AsymptoticHadwiger/ErrorTower.lean) makes $E_6(x^{1000})=t$ and gives the error term in (17.6).

The following check spells out all six logarithms in the statement.

```lean
import AsymptoticHadwiger
open AHC Filter Real

example : Goals.explicitError := AHC.explicitError

example : ∀ᶠ t : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), HadAtMost G t →
      G.chromaticNumber ≤ listChromatic G ∧
      (listChromatic G : ℝ) ≤ (2 + 2 /
        (log (log (log (log (log (log (t : ℝ)))))))^((1:ℝ)/1000))*t :=
  AHC.explicit_colour
```

## Additional proved results

* [Sharpness](AsymptoticHadwiger/Sharpness.lean) proves that $K_{a,a^a}$ has list chromatic number $a+1$ and Hadwiger number at most $a+1$. The declaration `AHC.optimal_lower` rules out every asymptotic coefficient below one in Theorem 2.
* [Small graphs](AsymptoticHadwiger/SmallGraphs.lean) proves that for fixed $s\geqslant 3$ and $0<\eta<1/(2s-3)$, every $K_s$-free graph of order at most $t^{1+\eta}$ is $\lceil t^{1-\eta/16}\rceil$-choosable for sufficiently large $t$.
* [Bounded clique number outside the roots](AsymptoticHadwiger/BoundedCover.lean) proves both conclusions of Theorem 3 when the vertices outside $A$ induce a $K_{201}$-free graph. The cover gives unit mass through every vertex and has total mass at most $t+3t^{999/1000}$. The exclusion multiset is allowed in full.
* [No exclusions](AsymptoticHadwiger/RootedCover.lean) gives mass exactly $t$ for any order, with marginal one on the root clique and $1/\lambda$ elsewhere for every $\lambda\geqslant 2$. The proof builds on the fractional colouring argument of B. Reed and P. Seymour, [Fractional colouring and Hadwiger’s conjecture](https://doi.org/10.1006/jctb.1998.1835) (1998).

## Mathematical sources

The result numbers refer to the manuscript above. The matching proof uses the nibble method of V. Rödl, [On a packing and covering problem](https://doi.org/10.1016/S0195-6698(85)80023-8) (1985). The polynomial Ramsey estimate in [Ramsey.lean](AsymptoticHadwiger/Ramsey.lean) uses the recurrence of P. Erdős and G. Szekeres, [A combinatorial problem in geometry](https://www.numdam.org/item/CM_1935__2__463_0/) (1935). The complete bipartite example is recalled by Z. Dvořák and K. Kawarabayashi in [their 2017 paper](https://doi.org/10.1016/j.ejc.2017.06.016). The project includes Lean proofs of these results.

<details>
<summary>Lean declarations for intermediate results</summary>

```lean
import AsymptoticHadwiger

#check AHC.rooted_cover
#check AHC.weighted_iff_dual
#check AHC.State.maximum_state
#check AHC.State.Valid.strong_duality
#check AHC.State.weighted_of_extremalBound
#check AHC.State.eventual_full_growth
#check AHC.State.Boundary.separator
#check AHC.State.Sample.joint_sampling
#check AHC.State.Sample.sampling_pieces
#check AHC.State.Sample.miss_end
#check AHC.State.Sample.two_ends
#check AHC.Schedule.levels
#check AHC.Matching.rounding
#check AHC.Path.Growth.minimal_path
#check AHC.Path.Growth.no_three
#check AHC.Path.Network.auxiliary
#check AHC.Path.Network.incompatible
#check AHC.Path.Network.interval_in_graph
#check AHC.Path.Growth.components
#check AHC.Path.Growth.repair
#check AHC.Local.sparse_cover
#check AHC.Local.partition_bound
#check AHC.Local.fixed_radius
#check AHC.Local.uniform_partition
#check AHC.Schedule.cells
#check AHC.Schedule.prepared
#check AHC.Schedule.Timing.prepare
#check AHC.Schedule.Timing.Input.colour
#check AHC.Schedule.Timing.rounding
#check AHC.gains
#check AHC.bounded_local
```

</details>
