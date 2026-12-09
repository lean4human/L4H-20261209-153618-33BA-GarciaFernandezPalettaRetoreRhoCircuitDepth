# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp circuit depth with +κ and ρ inhomogeneities (García Fernández–Paletta–Retore, Eq. (72))

## Original statement

    For an open chain of $N\ge 2$ sites let $S\subseteq\{1,\ldots,N-1\}$ be the sites with inhomogeneity $\rho$. All other sites, including site $N$, have inhomogeneity $+\kappa$. Consider one period of the circuit obtained from $M\propto t(\kappa)$. Its chronological gate order is $\widetilde K_N^L(\kappa)$ at site $N$, followed by $Y_j$ on bonds $(j,j+1)$ for $j=N-1,\ldots,1$, then $K_1^R(\kappa)$ at site $1$, then $V_j$ on the bonds with $j\in S$ in increasing $j$. Here $Y_j=W_j$ for $j\in S$ and $Y_j=U_j$ elsewhere.
    
    Every such circuit requires at least $N+1$ layers. The all-$+\kappa$ circuit takes exactly $N+1$ layers. For odd $N$ and each $1\le r\le (N-1)/2$, the placement
    $$
    S=\left\{\frac{N+1}{2}-r+1+2k : 0\le k<r\right\}
    $$
    has $r$ distinct allowed sites and its circuit also takes exactly $N+1$ layers. Thus it attains the minimum among placements with that fixed number of $\rho$ sites.

## Source or original work

    Miguel García Fernández, Chiara Paletta and Ana L. Retore, Open-boundary integrable quantum circuits with different geometries, arXiv:2607.02093v1 (2 July 2026). DOI 10.48550/arXiv.2607.02093. §3.3.1, “With inhomogeneities of types +κ and ρ”, pp. 24–25, Eqs. (72)–(74), Figures 13–14 and the paragraph immediately following Figure 14. Lemma 1 and Eq. (35), p. 12, give the factor order.

## Definitions and assumptions

    Use the labelled gate occurrences of the double-row transfer-matrix factorization, with $U=\check R(\kappa,-\kappa)$, $V=\check R(\kappa,\rho)$ and $W=\check R(\rho,-\kappa)$. A schedule assigns gates to layers, with strictly increasing layer numbers for occurrences that share a site in the stated chronological order. Gates on disjoint sites can be applied in the same layer. The depth is measured for this fixed circuit decomposition with the two individual boundary gates. The order follows Lemma 1. The $V$ factors in Eq. (72) have disjoint supports, so the attaining circuit also agrees with the product order printed in Eq. (73).
