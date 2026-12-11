# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting weak ascent sequences avoiding three equal entries

## Original statement

    Determine $w_{000}(n)$ for every $n\ge 0$. The Lean target expresses the enumeration through the following recurrence.
    
    After a nonempty prefix, let $H$ be one plus the number of weak ascents in the prefix. List the nonnegative values at most $H$ that have occurred fewer than twice, in increasing order. Let $c$ record how many more times each listed value may occur, either one or two, and let $L$ be the length of this list. Let $b$ be the number of listed values strictly less than the last entry of the prefix. Index $c$ from zero.
    
    For each $0\le j<L$, form $c^{(j,b)}$ by decreasing entry $j$ by one and removing it if it reaches zero. Append an entry equal to two if $j\ge b$. Define
    $$
    F_0(b,c)=1,\qquad
    F_{r+1}(b,c)=\sum_{0\le j<L} F_r\bigl(j,c^{(j,b)}\bigr)
    \qquad (r\ge 0).
    $$
    Prove that the enumeration is
    $$
    w_{000}(0)=1,\qquad w_{000}(m+1)=F_m\bigl(0,(1,2)\bigr)
    \qquad (m\ge 0).
    $$

## Source or original work

    Beáta Bényi, Toufik Mansour, and José L. Ramírez, Pattern Avoidance in Weak Ascent Sequences, Discrete Mathematics & Theoretical Computer Science, 2024. See the opening question in Section Three and the first row of Table Two on page fifteen.

## Definitions and assumptions

    Let $n\ge 0$. For $n\ge 1$, a weak ascent sequence is a word $x_1,\ldots,x_n$ of nonnegative integers with $x_1=0$ and
    $$
    x_i\le 1+\#\{j:1\le j<i-1,\ x_j\le x_{j+1}\}
    \qquad (2\le i\le n).
    $$
    The empty word is the unique weak ascent sequence of length zero. A word avoids the pattern $000$ if there are no indices $1\le i<j<k\le n$ with $x_i=x_j=x_k$. Write $w_{000}(n)$ for the number of such avoiding weak ascent sequences of length $n$.
