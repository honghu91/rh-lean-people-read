# Translates of ramified columns fill the row space

Let $\mathcal C$ be the column space, $\mathcal R$ the row space, $\mathcal P$ the Poincaré map, and $e_0$ the idempotent projection onto the row space. Let $E_{\rm ram}$ be the ramification operator for all level places. Its image is the space of ramified columns. [Poincaré map](#l13-datapoincare) · [The ramification operator and its image](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l197-dataramifyingop "Starts at the first subsection for these definitions or lemmas")

The bounds on the number of Bessel coordinates and the formal degree follow from the dimensions of symmetric powers and the Weyl formula. [Proof · Derive the coordinate count and formal degree](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean)

The dimension bound for the translated preimage comes from the Poincaré second moment. The abstract dimension estimate uses an energy bound on the fixed-vector contribution, which in turn uses the one-sided Siegel formula and adelic sieving. [Proof · From the second moment to the dimension of the preimage](/proof/notes?file=src%2FNew%2FFilling%2FMoments.lean#l301-fillingfitsexists_translate_finrank_comap_le)

## Dimension bound for the preimage

### L13 Data.poincare

Identify $\mathcal C$ with the finite-dimensional Bessel coordinate space through the column coordinate isomorphism. Then apply the Poincaré map from the filling data. The composite $\mathcal P$ sends a column to a form on $Y_0$ of the prescribed infinity type and principal level. [Lean source · Compose the column coordinates with the Poincaré map](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=14#L11)

### L22 Data.ramifiedColumns_fill_rows

**Proposition.** Suppose $c\ne0$ and let $F\subseteq\mathcal R$ be any subspace with $\varphi=\dim F/\dim\mathcal R$. There is a translate $s$ in the finite level group such that

$$
\dim\bigl(|\mathcal G|e_0s\mathcal P\,cE_{\rm ram}\bigr)^{-1}(F)
\le\left(\frac{1+\varphi}{2}+b^{-2}\right)\dim\mathcal C.
$$

**Apply the abstract filling lemma.** In column coordinates the Poincaré map is its map $Q$. The principal representation is unitary. The Petersson pairing identifies the matrix coefficients of translates of the Poincaré series produced by $Q$ with the amplitude sums times a positive volume constant. The projection $e_0$ corresponds to the tensor product of the central idempotents at the chosen places. The lemma `bad_share_le` bounds each local bad contribution by $b^{-8}/2$, and the mass estimate on the row dimension gives the bound on the projection rank. These are the hypotheses of the abstract filling lemma. [Lean source · Unitarity, the Petersson pairing, and the local bad contributions](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=31#L24) · [Proof of the mass bound on the row dimension](/proof/notes?file=src%2FNew%2FFilling%2FRowDimension.lean#l15-datafinrank_rows_le_mass) · [Lemma · Abstract filling](/proof/notes?file=src%2FNew%2FFilling%2FMoments.lean#l301-fillingfitsexists_translate_finrank_comap_le)

**Return to column coordinates and include ramification.** Identify the projection in that lemma with $e_0$, and transfer the dimension of its preimage back to $\mathcal C$ using the column coordinate isomorphism. We obtain an $s$ for which $P_F=(|\mathcal G|e_0s\mathcal P)^{-1}(F)$ has dimension at most

$$
\left(\frac{1+\varphi}{2}+\frac{19}{2b^4}\right)\dim\mathcal C .
$$

Multiplying by the positive group order $|\mathcal G|$ or the nonzero scalar $c$ preserves membership in a linear subspace. After including $E_{\rm ram}$, the required preimage is $E_{\rm ram}^{-1}(P_F)$. The dimension bound for preimages under the ramification operator adds at most $f\dim\mathcal C/(N-1)$. The level prime satisfies $N-1\ge b^9$. Using the data's scale bounds gives $19/(2b^4)+f/(N-1)\le b^{-2}$, which proves the assertion. [Lean source · Identify the projection and coordinates and add the ramification error](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=40#L32) · [Lemma · Preimage dimension under the ramification operator](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l236-dataramifyingop_finrank_comap_and_short)

[Lean source](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=40#L22)

### L45 Data.finrank_rows_ne_zero

If $\dim\mathcal R=0$, apply the previous proposition with $F=\mathcal R$ and $c=1$. The preimage is then all of $\mathcal C$, and $\dim F/\dim\mathcal R=0$ under Lean's convention for real division by zero. This gives

$$
\dim\mathcal C\le(\tfrac12+b^{-2})\dim\mathcal C .
$$

The column coordinates give $\dim\mathcal C>0$, and the scale bounds give $b^{-2}<\tfrac12$. This is a contradiction. [Lean source · Apply the filling theorem to the full row space](/?file=src%2FNew%2FFilling%2FFillingTheorem.lean&view=source&end=47#L42)
