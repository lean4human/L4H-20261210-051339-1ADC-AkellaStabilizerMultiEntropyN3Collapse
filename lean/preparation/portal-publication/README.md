# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Four-party genuine multi-entropy collapse for stabilizer states at replica index 3 (Akella–Iizuka–Miyata)

## Original statement

    Let $N\in\mathbb N$ and let $\psi:(\{0,1\}^N)\to\mathbb C$ be a normalized pure qubit stabilizer state. Assign each qubit to one of the four labelled parties $A,B,C,D$, allowing empty parties.
    
    Prove that for every genuine multi-entropy convention parameter $a\in\mathbb R$,
    $$\mathrm{GM}^{(4)}_3(A:B:C:D)=-\left(a-\frac19\right)I_{3,3},$$
    where $I_{3,3}$ is the Rényi tripartite information at replica index $3$, defined by Eq. (1) of the paper, and $\mathrm{GM}^{(4)}_3$ is defined by Eq. (5).
    
    Establish also that for every number of party labels $q\in\mathbb N$ and every assignment of the same qubits to those labels, the replica invariant $Z_3^{(q)}$ is a strictly positive real number. In particular, the logarithms used in the four-party identity are defined.
    
    This is the four-party, $n=3$ case of the collapse conjecture in the introduction. In §VI the authors explicitly ask for a counting argument for this case.

## Source or original work

    Sriram Akella, Norihiro Iizuka and Akihiro Miyata, Genuine Multi-Entropy in the Toric Code, arXiv:2607.06050v2 (2026), DOI 10.48550/arXiv.2607.06050. §I, Eq. (3), p. 2; §III, Eqs. (15)–(16), p. 5; §VI, p. 13, the first paragraph of open questions; definitions in Eqs. (1), (5) and Appendix A, Eqs. (A2)–(A6).

## Definitions and assumptions

    The normalization is $\sum_{x\in\{0,1\}^N}|\psi(x)|^2=1$. The stabilizer condition means that $\psi\ne 0$ and the common $+1$ eigenspace of finitely many tensor products of single-qubit matrices in $\{1,-1,i,-i\}\cdot\{I,X,Y,Z\}$ is precisely the complex line spanned by $\psi$.
    
    Use the replica convention of Appendix A. For an assignment $c:\{1,\ldots,N\}\to\{1,\ldots,q\}$ and positive integer $n$, let $R=(\mathbb Z/n\mathbb Z)^{q-1}$, with the exponent understood as natural-number subtraction. Let $t_j$ add $1$ in coordinate $j$ for $j<q$, and let $t_q$ be the identity. Write $x_r\in\{0,1\}^N$ for the computational-basis label of replica $r\in R$. Then
    $$Z_n^{(q)}(c;\psi)=\sum_{x:R\to\{0,1\}^N}\prod_{r\in R}\overline{\psi(x_r)}\,\psi\big((x_{t_{c(u)}(r)}(u))_{u=1}^N\big).$$
    The four-party identity uses
    $$S_n^{(q)}=\frac{1}{(1-n)n^{q-2}}\log\left(\frac{Z_n^{(q)}}{(Z_1^{(q)})^{n^{q-1}}}\right),$$
    with natural logarithms of the real quotient (the normalization gives $Z_1^{(q)}=1$). In this formula $q=2,3,4$ and $n=3$.
    
    Write $T_n$ for the sum of the four bipartite cuts $ABC:D,ABD:C,ACD:B,BCD:A$, and $B_n$ for the sum of the three bipartite cuts $AB:CD,AC:BD,AD:BC$, using $S_n^{(2)}$ in each cut. Write $M_n$ for the sum of $S_n^{(3)}$ over the six mergers $AB:C:D,AC:B:D,AD:B:C,BC:A:D,BD:A:C,CD:A:B$. Thus $I_{3,n}=T_n-B_n$ and
    $$\mathrm{GM}^{(4)}_n=S_n^{(4)}-\frac13 M_n+\frac13 T_n-aI_{3,n}.$$
    The Lean target allows all natural $q$ for positivity, including the degenerate $q=0$ assignment when $N=0$.
