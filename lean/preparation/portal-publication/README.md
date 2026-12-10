# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite-state enumeration of bounded-jump pattern avoiders

## Original statement

    For which classical permutation patterns $\tau$ does the class $C_{n,m}(\tau)$ admit a finite-state description for each fixed positive jump bound $m$? More precisely, is there, for every such $m$ and $\tau$, a deterministic finite automaton depending only on $m$ and $\tau$ that accepts exactly the successor codes of the permutations in $C_{n,m}(\tau)$ at every length $n$?
    
    For the increasing pattern $12\cdots k$, can one count the permutations with $\operatorname{LIS}(\pi)\le k-1$ and jump bound $m$ in $f(m,k)n^{O(1)}$ time, with the polynomial degree independent of $m$ and $k$?

## Source or original work

    Nathaniel Nadler, 123-Avoiding Permutations with an Adjacency Constraint, arXiv:2610.02526v1, 1 October 2026. DOI 10.48550/arXiv.2610.02526. §9.2, “Other pattern restrictions,” p. 47.

## Definitions and assumptions

    Let $n\ge 0$ and $m,k\ge 1$. A permutation $\pi\in S_n$ avoids $\tau$ if it has no subsequence whose entries have the same relative order as $\tau$. Write $\operatorname{Av}_n(\tau)$ for the set of those permutations and set
    $$
    C_{n,m}(\tau)=\{\pi\in\operatorname{Av}_n(\tau):|\pi_{i+1}-\pi_i|\le m\ \text{for every }1\le i<n\}.
    $$
    The successor code is a word over $A_m=\{-m,-m+1,\ldots,m\}$ indexed by the values $1,\ldots,n$. At value $\pi_i$ it records $\pi_{i+1}-\pi_i$ if $i<n$ and $0$ if $i=n$. The empty permutation has the empty code. For the increasing pattern, avoidance is equivalent to having longest increasing subsequence length at most $k-1$.
    
    For a finite automaton with transition function $\delta$, let $D_t(q)$ count the accepted continuations of length $t$ from state $q$. It starts at $D_0(q)=1$ for accepting states and $0$ otherwise, and obeys
    $$
    D_{t+1}(q)=\sum_{a\in A_m}D_t(\delta(q,a)).
    $$
    Each $D_t(q)$ is at most $(2m+1)^t$. The recurrence uses at most $|Q|(2m+1)$ additions per layer for a state set $Q$. With ordinary binary addition this gives the quadratic bit-time bound in $n+1$, with a factor depending on the fixed automaton, including its one-time construction.
