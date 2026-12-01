# From twisted volume ratios to covolume bounds

Fix admissible data $D$. Write $D_0=\dim_{\mathbb C}\mathcal R$, $H=D.\mathrm{mainHeight}$, and $\ell=D.\mathrm{logB}\cdot D.\mathrm{budget}$. Set $\mathfrak z(\vartheta)=\det(\Theta_\vartheta^*\Theta_\vartheta)$. At a $p$-adic embedding $\iota$, choose a suitable twist $\vartheta_\iota$ and write $Q_\iota=\mathfrak z(\vartheta_\iota)/\mathfrak z(1)$. [Definition of the lifting-chain volume](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l27-data%CE%B8 "Starts at the first subsection for these definitions or lemmas") · [Conditions on the twists](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l250-datab%E2%82%80 "Starts at the first subsection for these definitions or lemmas")

## Two height inequalities

### L19 Data.heightLe_volume_ratio_sq

For a suitable family of twists, $\operatorname{HeightLe}(2D_0(2\ell-H),Q^{-2})$. Write the chain volume as a normalization factor times $m$ single-step volumes. Sum the height bounds for the $m$ inverse ratios. The identities $mkB_0=\mathcal B$ and $mk\mathscr U=H$ leave the main term $-D_0H$. Square the inverse ratio and add the height contribution of the normalization factor. [Derivation for a single inverse ratio](/proof/grh#单次提升的逆体积比) · [Multiply along the chain and square](/proof/grh#提升链的逆平方体积比) · [Lean source · Sum the single-step bounds and the normalization contribution](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=32#L16)

### L39 Data.heightLe_volume_rows

Let $y$ be a family of $n\ge(1-4/b^2)D_0$ independent row vectors with integrality index at most $\delta$. Suppose their untwisted lifts have squared covolume at most $e^V$ at every complex embedding. Then $\operatorname{HeightLe}(V+2\delta+D_0 b,Q)$.

**Proof.** Add $D_0-n$ auxiliary rows to complete the family to a basis. Use the untwisted Gram determinant as the common auxiliary number in the height bound. At the complex embeddings, apply Fischer's inequality and the mixed Gram bound. At a finite place, take separate matrices of linear combinations for the embedding and its conjugate. Their determinant lower bounds together contribute $2\delta$ to the height bound. Including the correction factors for the auxiliary rows gives a total height cost of at most $(D_0-n)b^3/4\le D_0b$ for completing the basis. [The Gram determinants and the cost of completing the basis](/proof/grh#正向体积比的-gram-行列式) · [Lean source · Apply the auxiliary rows and the determinant lemma](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=58#L36)

## Upper and lower covolume bounds

### L63 Data.integral_forms_long

Under the same hypotheses on $y,n,V,\delta$, choose a suitable family of twists using the existence lemma. The injectivity of the lifts makes all $\mathfrak z$ nonzero. Multiply the height bounds for the two factors in $Q^2Q^{-2}=1$. The height of the constant family $1$ is nonnegative, giving the following inequality.

$$
0\le2(V+2\delta+D_0b)+2D_0(2\ell-H).
$$

Rearrange and use $b\le\ell$ to obtain $D_0(H-3\ell)\le V+2\delta$. [Lean source · Choose the twists and apply the scale bound](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=71#L60) · [The height of a constant family and the product formula](/proof/grh#用乘积公式取得下界)

### L78 Data.exists_family_covolumeSq_le

By the short-forms lemma and the lemma on translates, take a spanning set $S$ of short columns and a finite set $J$ of translates. The common scaling $q$ is nonzero and $S$ spans the ramified column space, so choose a basis of the span of $\{B_s\phi:s\in J,\ \phi\in S\}$ from members of that set. Its cardinality $n$ is at least $(1-4/b^2)D_0$, and its integrality index can be bounded by $\delta\le |J|\,d_{\mathcal C}\mathcal B\le5D_0\log(1+b^2)\mathcal B$. Each lifted vector has squared norm at most $e^{H-mr+\ell}$. Hadamard's inequality bounds the squared covolume by the product of those squared norms, which is at most $e^{n(H-mr+\ell)}$. [Lean source · Choose a basis and use Hadamard's inequality](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=92#L75) · [Derivation of the short forms and translate bounds](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean)
