# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Radial extremality of boundary spectra of stochastic matrices

## Original statement

    For every positive integer $n>3$, is every point of $\partial\mathrm{SL}_1^n$ radially extremal? The conjectured inclusion is
    $$\partial\mathrm{SL}_1^n\subseteq E_n.$$
    Thus it asserts that every $x=(1,x_2,\ldots,x_n)$ in $\partial\mathrm{SL}_1^n$ belongs to $\mathrm{SL}_1^n$ and that, for every real $\alpha>1$,
    $$ (1,\alpha x_2,\ldots,\alpha x_n)\notin\mathrm{SL}_1^n. $$

## Source or original work

    Charles R. Johnson and Pietro Paparella proposed this conjecture in Perron similarities and the nonnegative inverse eigenvalue problem, preprint version four, Section Nine, Conjecture Nine dot Two on page twenty-seven.

## Definitions and assumptions

    For a positive integer $n$, a row stochastic matrix is a real $n\times n$ matrix $A=(a_{ij})$ with $a_{ij}\ge 0$ for all $i,j$ and $\sum_{j=1}^n a_{ij}=1$ for each $i$. Let $\mathrm{SL}_1^n$ consist of the ordered complex vectors $x=(x_1,\ldots,x_n)$ with $x_1=1$ for which some such matrix $A$ has eigenvalue multiset $\{x_1,\ldots,x_n\}$, counted with algebraic multiplicity. Equivalently, its characteristic polynomial over $\mathbb C$ satisfies
    $$\det(tI_n-A)=\prod_{i=1}^{n}(t-x_i).$$
    Write $\partial\mathrm{SL}_1^n$ for the topological boundary in $\mathbb C^n$ with its usual topology. Let $\pi_1(x)=(x_2,\ldots,x_n)$ be the projection deleting the first coordinate. The set $E_n$ consists of the $x\in\mathrm{SL}_1^n$ such that $\alpha\pi_1(x)\notin\pi_1(\mathrm{SL}_1^n)$ for every real $\alpha>1$.
