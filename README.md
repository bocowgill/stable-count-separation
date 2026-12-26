# Quantitative separation of ordinary and count-weighted stable matching markets

Private Palomar draft for author review.

Consider $`n`$ firms and $`n`$ workers. Both directional utilities on every pair are independent rate-one exponential draws. A pair blocks if switching would give both members a gain strictly above the threshold

```math
\varepsilon_n=\frac{\log n}{6\sqrt n}
```

Let $`N_n(P)`$ count the stable perfect matchings of a market $`P`$. The ordinary market law draws the utilities once. The count-weighted law gives a market weight proportional to $`N_n(P)`$. This is the law obtained by drawing a market and a uniform perfect matching independently and conditioning on the matching being stable.

The proposed entry contains two statements.

**1. Quantitative separation.** There is a constant $`c>0`$ such that for all sufficiently large $`n`$ a measurable market event $`E_n`$ satisfies

```math
P_n(E_n)+Q_n(E_n^{\mathsf c})\le \exp\!\bigl(-c(\log n)^2\bigr).
```

Here $`P_n`$ is the ordinary law and $`Q_n`$ is the count-weighted law.

**2. Upper tail for the normalized stable count.** For some $`c'>0`$ and all sufficiently large $`n`$,

```math
P_n\!\left(\frac{N_n}{\mathbb E_{P_n}N_n}\ge
  \exp\!\bigl(-c'(\log n)^2\bigr)\right)\le
  \exp\!\bigl(-c'(\log n)^2\bigr).
```

Even at this vanishing switching cost, the expected number of stable matchings substantially overstates the count in most realized markets. The separation concerns the distribution of markets. The result gives an upper bound on the count relative to its mean.

[Pittel and Rudov](https://doi.org/10.1007/s00182-026-01016-x) study expected counts under relaxed stability. The registered [zero-cost count theorem](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000086&version=2) establishes concentration around the mean when the switching cost is zero. The registered [conditional log-rank theorem](https://palomar-registry.org/entry?id=PALOMAR-2026-11-09-000007&version=2) studies partner ranks under fixed-matching stability conditioning. The present entry gives a quantitative result for positive switching costs and explicitly compares the resulting market laws.

Codex helped formalize the argument in Lean and prepare this review draft.

[Proof outline](PROOF.md) · [Draft metadata](formalization.yaml)
