# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shibata et al.’s ternary Cartesian-tree square avoidance conjecture at minimum half-length three

## Original statement

    Does there exist a one-sided infinite word $w:\mathbb{N}\to\{0,1,2\}$ such that for every starting index $i\ge 0$ and every integer half-length $h\ge 3$, the two adjacent factors have different Cartesian trees?
    
    $$\operatorname{CT}(w[i:i+h])\ne\operatorname{CT}(w[i+h:i+2h]).$$

## Source or original work

    Hiroki Shibata, Takuya Mieno, Dominik Köppl, and Shunsuke Inenaga, Relaxation of Square-Freeness, arXiv:2607.00674v2 (14 July 2026). Table 1, printed and PDF p. 2, and Table 2, printed and PDF p. 11, Cartesian-Tree Equivalence, row σ = 3 and column ℓ = 3. The length convention is in §2, printed and PDF p. 3.

## Definitions and assumptions

    The alphabet is ordered by $0<1<2$. The factor $w[a:b]$ starts at $a$ and stops before $b$. The Cartesian tree of a nonempty factor uses the leftmost occurrence of its smallest letter as the root and applies the same rule to the portions before and after it to obtain the left and right subtrees. The empty factor gives the empty tree. Compare the ordered unlabeled tree shapes. The two halves of a Cartesian-tree square have the same shape. The cutoff applies to their total length $2h\ge 6$.
