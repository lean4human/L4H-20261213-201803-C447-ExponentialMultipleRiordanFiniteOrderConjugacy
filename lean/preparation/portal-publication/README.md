# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite-order conjugacy classes in exponential multiple Riordan groups

## Original statement

    Classify the conjugacy classes of finite-order elements of $\mathrm{EMR}_{\ell}$. Prove that each such class contains a unique diagonal representative with entry $c_r\omega^n$ at index $\ell n+r$, specified by a unique tuple $(\omega,c_0,\ldots,c_{\ell-1})$ of complex roots of unity. Prove also that a diagonal array of this form with nonzero complex parameters has finite order if and only if every parameter is a root of unity.

## Source or original work

    Tian-Xiao He. Exponential Double and Multiple Riordan Arrays as Fiber Products. First arXiv version, 2026. Page 27, Section 6, Question 6.2, opening classification clause.

## Definitions and assumptions

    Work over $\mathbb{C}$ and let $\ell\ge 2$ be an integer. Describe an element of $\mathrm{EMR}_{\ell}$ by the symbols $(G_r,F)$ of its residue blocks, indexed by $0\le r<\ell$. The row and column indices of block $r$ are $\ell n+r$ and $\ell k+r$, and its weights are $w_{r,n}=(\ell n+r)!$. Its matrix entry at those indices is
    $$
    \frac{w_{r,n}}{w_{r,k}}[x^n]\bigl(G_r(x)F(x)^k\bigr).
    $$
    Entries between distinct residue classes vanish. The formal power series satisfy $G_r(0)\ne 0$ for each $r$, $F(0)=0$, and $[x]F(x)\ne 0$. All blocks of one element share the substitution $F$. The multiplication in each block is $(G,F)(H,J)=(G\,H(F),J(F))$ in symbol coordinates.
