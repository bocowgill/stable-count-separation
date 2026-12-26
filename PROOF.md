# Proof outline for the Palomar draft

Let $`P_n`$ be the ordinary law and $`Q_n`$ have density $`N_n/\mathbb E N_n`$ with respect to $`P_n`$. Deferred acceptance gives $`N_n\ge1`$. Relabeling workers shows that any invariant market event has the same probability under $`Q_n`$ as under the ordinary law conditional on diagonal stability.

## The detector

Replace the exponential utilities $`U,V`$ by the uniform marks $`X=e^{-U}`$ and $`Y=e^{-V}`$. Use a grid of spacing $`1/n^3`$ on $`[0,1]`$. The detector looks for a rectangle $`[0,s]\times[0,t]`$ whose ordinary expected count is at most $`2n`$ and whose count falls below that expectation by a fixed positive multiple of $`n\varepsilon_n`$.

Under the ordinary law the count is a sum of $`n^2`$ independent indicators of mean $`st`$. A bounded-variable Chernoff bound controls each rectangle by $`\exp(-c_1n\varepsilon_n^2)`$. Summing over the polynomial-size grid changes only the constant in the eventual exponential bound.

## The diagonal scores under stability conditioning

Let $`a=e^{-\varepsilon_n}`$, and write $`x_i=aX_{ii}`$, $`y_i=aY_{ii}`$, $`A=\sum x_i`$, $`B=\sum y_i`$. The density on $`[0,a]^{2n}`$ is proportional to

```math
W(x,y)=\prod_{i\ne j}(1-x_i y_j).
```

The kernel bound $`W(x,y)\le e^{9/8-AB}`$ follows from the quadratic upper bound on $`\log(1-z)`$ and Cauchy–Schwarz.

For the upper bound, partition $`A\in[0,n]`$ into intervals of width $`1/n`$. For a bin with upper endpoint $`s>0`$, put $`r=n/s`$. In the bin, $`-AB+rA+sB\le n+1`$. This bounds the kernel on each bin by a common multiple of the product of independent exponential densities at rates $`r`$ and $`s`$.

For the lower bound, take both rates equal to $`\sqrt n`$. The sum of either array is within $`16`$ of $`\sqrt n`$, its sum of squares is at most $`16`$, and its maximum is at most $`1/2`$ with probability at least $`1/2`$ for all large $`n`$. The bounds follow from the variance and second moment of a rate-one exponential and its exponential tail. For the two arrays together, the reference probability is at least $`1/4`$. On this region the likelihood ratio is at least $`e^{n-768}/n^n`$. This follows from
$`-AB+\sqrt n(A+B)=n-(A-\sqrt n)(B-\sqrt n)`$
and $`\log(1-z)\ge -z-2z^2`$ for $`z\le1/2`$.

Under all the upper comparison densities, the shape $`(AB/n,nx/A,ny/B)`$ has the same reference representation, as the product of the two standard sample means and the two normalized standard exponential arrays. The upper comparison and lower normalizer transfer any bad shape probability to the stable-conditioned law with loss at most a constant times $`n^2+1`$. This argument uses finite bins in place of the Gamma–Dirichlet change of variables in the earlier private proof.

## The deficit under stability conditioning

Set $`s=A/n`$, $`t=B/n`$. Conditional on the diagonal marks and stability, off-diagonal cells remain independent, each restricted to the complement of its blocking rectangle. The probability that an off-diagonal cell lies in the test rectangle is

```math
\frac{st-\min(x_i,s)\min(y_j,t)}{1-x_i y_j}
```

The diagonal cells contribute a deterministic count.

In the reference model, exponential concentration controls the two sample means, the clipped averages and the paired cutoff average. A union bound controls the maxima. The clipped limit is $`m=1-e^{-1}`$, and the paired cutoff average is bounded near $`(1-e^{-a})^2`$. The difference
$`m^2-(1-e^{-a})^2`$ is at least a positive constant times $`\varepsilon_n`$. Together with the conditional cell formula, this creates a deficit of order $`n\varepsilon_n`$ in the conditional mean. A Chernoff bound controls the off-diagonal count about that mean. Rounding both rectangle coordinates down to the grid loses at most $`2/n`$ in ordinary expected count and can only lower the realized count. Thus $`Q_n(E_n^{\mathsf c})`$ is exponentially small in $`n\varepsilon_n^2=(\log n)^2/36`$.

## From separation to the normalized count

Write $`X_n=N_n/\mathbb E N_n`$. For $`0<b\le1`$,

```math
b\,P_n(X_n\ge b)\le P_n(E_n)+Q_n(E_n^{\mathsf c}).
```

The term outside $`E_n`$ follows by integrating $`X_n`$ over $`\{X_n\ge b\}\cap E_n^{\mathsf c}`$. Choosing $`b`$ as the square root of the sum bound gives the second theorem.
