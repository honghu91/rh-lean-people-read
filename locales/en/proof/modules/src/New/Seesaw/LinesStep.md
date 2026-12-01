# String valuation bounds in one constant-term step

For a finite idèle write $\ell_w(z)=-\operatorname{ord}_w(z)$ for its integer logarithmic valuation. Then $\ell_w(\varpi_w)=-1$ and $\ell_w(\bar z)=\ell_{\bar w}(z)$. Denote the string diagonal entries of a triangular basis adapted to the lattice by $\beta_i$. To compare these entries across adjacent unfoldings, first bound the opposite string coordinates and then extract local integrality from a nonzero constant term. [Integer logarithmic valuation](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean#l11-idelelogval) · [String Gram entry in an adapted basis](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l54-gradingisadaptedatgram_string_entry)

The single-step argument gets its integral vector from the support of the nonzero finite constant term. [Extracting an integral vector from a nonzero constant term](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l46-zerotermfin_support)

## The bound for opposite string coordinates

### L17 Grading.IsAdaptedAt.ideleLogVal_add_rev_nonpos

Assume $E$ is stably unramified and $N=\pi\bar\pi$ is a squarefree level split along $P$. If the string length $s$ is odd, assume no finite Bessel element $n$ and $w\in P$ give the containment $(nx)^{-1}K_w(X)(nx)\subseteq K_w(V)$, with the smaller group embedded by the grading. Write $\beta$ for the string diagonal entries of the adapted basis at $x$. It differs from $V.x_{\!f}x$ by an integral invertible change of basis, so its Gram matrix is integral. Take the Gram entry of the $i$th string vector and its opposite $i^{\rm rev}$. If $i\ne i^{\rm rev}$, the original Gram entry is $1$, giving [Definition of a squarefree split level](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l58-issplitsquarefree)

$$
\ell_w(\beta_i)+\ell_{\bar w}(\beta_{i^{\rm rev}})\le0.
$$

If $i=i^{\rm rev}$, the original Gram entry is $-N$, so the same sum is at most $\operatorname{ord}_w(N)$. This bound can be positive only at the centre of an odd-length string and at a place $w$ above the split level $N$. It is then at most $1$. Exchanging $w,\bar w$ if needed, take $w\in P$, where $P$ is the set of places chosen for $\pi$. Suppose the sum is $1$. [Lean source · The integral Gram entry leaves only the middle index](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=25#L14)

Write $i_0$ for the middle index. Define a diagonal matrix $d$ which is $1$ on the degree-zero block and has string diagonal

$$
\gamma_i=
\begin{cases}
\beta_i,&i\le i_0,\\
\overline{\beta_{i^{\rm rev}}}^{-1},&i>i_0.
\end{cases}
$$

At the split pair $w,\bar w$, choose a unitary translation $y$ with $(V.x_{\!f}yx)_w=d_w$ and component $1$ outside the pair. Extend the required invertible matrix at $w$ to the split unitary group, with the component at $\bar w$ determined by unitarity. Take an adapted basis at $yx$ with diagonal entries $\beta'_i$. At $w$ the new valuations equal those of $\gamma_i$. Outside $w,\bar w$ the old and new valuations agree because the matrix components there are unchanged. [Lean source · Constructing $d$ and the unitary translation supported on the split pair](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=35#L26)

The component at $\bar w$ of the comparison matrix $(V.x_{\!f}yx)^{-1}d$ equals the component of $d^*Jd$ at $\bar w$, by the equality at $w$ and unitarity. It is integral because the product of each opposite pair away from the middle is $1$, and the middle entry is integral by the bound $1$ for the valuation sum. The one-sided comparison of adapted bases gives $\ell_{\bar w}(\gamma_i)\le\ell_{\bar w}(\beta'_i)$. For $i<i_0$, the reverse inequality follows from the opposite-coordinate Gram bound for the new lattice and $\ell_w(\beta'_{i^{\rm rev}})=\ell_w(\overline{\beta_i}^{-1})$. For $i=i_0$ it follows from the middle Gram bound and equality of the old valuation sum with $1$. Thus for every $i\le i_0$, the adapted bases at $x$ and $yx$ have the same valuations at all places. [Comparing valuations from local components and integrality](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l68-gradingisadaptedbasisidelelogval_le) · [Lean source · The Gram comparison at $\bar w$ and the middle entry](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=41#L33)

The Bessel orbit theorem for equal valuations gives $k\in K_f$ and a finite Bessel element $r$ with $rx=(yx)k$. At $w$, this gives $(V.x_{\!f}rx)_w=d_w k_w$. A local maximal compact element on the degree-zero block has rational coordinate matrix $\operatorname{diag}(A,1)$, which commutes with $d_w$. The component at $w$ after conjugation by $rx$ is therefore $k_w^{-1}\operatorname{diag}(A,1)k_w$, still integral and invertible. Unitarity gives integrality at $\bar w$, and at the other places the components are $1$. This gives exactly the local containment that the hypothesis excludes. The valuation sum in the middle is therefore also nonpositive. [Equal string valuations determine the Bessel orbit](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l84-gradingisadaptedatexists_mem_besselfin) · [Lean source · Commuting the degree-zero block with the string diagonal at $w$](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=50#L42)

[Lean source](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=50#L17)

## Passing valuations to the neighbouring lattice through a nonzero constant term

### L57 Grading.HasNearLines.step

Let the old string length be $s$ and the new length be $s'=s-1$. The old and new scale exponents $m,m'$ satisfy $m=m'$ for odd $s$ and $m=m'+1$ for even $s$. Set $A=a/\bar a$. The local valuations of the grading constant $c$ equal those of $a\bar a$. In the old adapted basis $B$, the valuation of the string entry $\gamma_j$ differs from the standard scale by at most $k$ on $Q\cup\bar Q$ and agrees elsewhere. Take any adapted basis $B'$ of the new lattice with string entries $\gamma'_i$. The goal is the same condition on the new lattice with scale exponent $m'$ and error bound $k+1$. [The condition that string valuations stay close to the standard scale](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l42-gradinghasnearlines) · [Lean source · Scale, modulus, and nonzero constant-term hypotheses](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=64#L53)

**Extract an integral matrix.** Write $F_x=V.x_{\!f}x_f$ and $F_{x'}=V'.x_{\!f}x'_f$, and let $T$ be the string frequency matrix for the step. Let $g$ be the finite unitary action on the Hom space, acting on matrices by $L\mapsto x'_f L x_f^{-1}$. Take $M=bg$ and $M'=\bar b^{-1}g$, so $M(M')^*=1$. The finite input data are invariant under translations by $b$ times the standard lattice. After moving the data by $g$, they are invariant under translations by $M$ times that lattice. Since the constant term is nonzero, the support theorem gives an integral matrix $L$ in the standard Hom lattice such that the frequency translation differs from $M'L$ by a vector with zero coordinates in negative degrees. The Hom degree is target degree minus source degree. The constant term uses the zero term for the positive-degree isotropic frame, whose Gram dual tests exactly the negative-degree coordinates. [Support theorem for a nonzero finite zero term](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l46-zerotermfin_support) · [Gram-dual projection for the positive-degree frame](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean#l160-gradingexists_splitting_constterm) · [Lean source · Support theorem and extraction of negative-degree entries](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=82#L70)

Put $W=F_{x'} L F_x^{-1}$. The finite frequency coordinates are $\alpha^{-1}(V'.x_{\!f})^{-1}T V.x_{\!f}$. Thus in rational coordinates the negative-degree equality makes $W$ agree with $(\bar b/\alpha)T$ wherever the target degree is strictly smaller than the source degree. On the other hand $F_x^*JF_x=1$, so the matrix

$$
B'^{-1}W J^{-1}(B^{-1})^*
=(B'^{-1}F_{x'})\,L\,(B^{-1}F_x)^*
$$

is integral because the changes of basis on both sides are integral, as is $L$. [The frequency in finite Hom coordinates](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l37-spacefincoord_homatpoint) · [Lean source · Changing to adapted bases and using integrality](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=87#L83)

Take the $i$th new-string row of the integral matrix and the old-string column $j=s-1-i$. Triangularity bounds the target degrees in the sum above by the degree of the $i$th new-string vector, and the source degrees below by the degree of the $i$th old-string vector. The two bounds differ by $1$, so the contributing entries of $W$ can be replaced by $(\bar b/\alpha)T$. The nonzero entries of $T$ have matching string indices. Triangularity forces target index at least $i$ and source index at most $i$, leaving just the term with both indices equal to $i$. At the middle position, $-N$ in $T$ cancels its inverse in $J^{-1}$. Let $d_i$ be the indicator of the condition that $s'$ is odd if and only if $i\le\operatorname{rev}_{s'}(i)$. The remaining integral element is

$$
c^{d_i}\frac{\bar b}{\alpha\,\overline{\gamma_j}\gamma'_i}.
$$

[Nonzero entries of the string frequency matrix](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l23-gradingstringmap) · [Lean source · Keeping a single term and cancelling the middle factor of $N$](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=94#L88)

**Compare valuations by integrality.** For a string of length $u$ set $r_u(j)=1$ if $u$ is odd. For even $u$, the value $r_u(j)$ is $a^{-1}$ in the first half and $\bar a$ in the second. The old and new standard scales are $A^m r_s(j)$ and $A^{m'}r_{s'}(i)$. The integral element above gives

$$
\ell_w(\gamma'_i)\ge
\ell_{\bar w}(b)-\ell_w(\alpha)-\ell_{\bar w}(\gamma_j)+d_i\ell_w(c).
$$

The modulus hypothesis gives $\ell_{\bar w}(b)-\ell_w(\alpha)\ge-\ell_w(a)-\mathbf 1_{\bar w\in Q}$. The old estimate gives $\ell_{\bar w}(\gamma_j)\le\ell_{\bar w}(A^m r_s(j))+k\mathbf 1_{w\in Q\cup\bar Q}$. Substitute both inequalities. If $s$ is odd, $d_i$ is $1$ in the second half of the new even string, so $-\ell_w(a)+d_i\ell_w(a\bar a)$ is precisely the new contribution from the two half-string scales. If $s$ is even, $d_i$ is $1$ in the first half of the new odd string, and the old opposite index $j$ lies in the opposite half. In both halves $-\ell_w(a)-\ell_{\bar w}(r_s(j))+d_i\ell_w(a\bar a)$ equals $-\ell_w(A)$, reducing $m$ to $m-1=m'$. Thus

$$
\ell_w(\gamma'_i)\ge\ell_w(A^{m'}r_{s'}(i))-(k+1)\mathbf 1_{w\in Q\cup\bar Q}.
$$

Finally, use the new opposite-coordinate inequality $\ell_w(\gamma'_i)+\ell_{\bar w}(\gamma'_{i^{\rm rev}})\le0$ and apply the lower bound at the conjugate place to the opposite string coordinate. The two opposite standard valuations sum to zero, and the error indicator is invariant under conjugation. This gives the required upper bound. Together, the bounds make the error at most $k+1$ on $Q\cup\bar Q$ and zero outside it. [Lean source · Expanding the scales and the opposite valuations to obtain both bounds](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=69#L63)

[Lean source](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=94#L57)
