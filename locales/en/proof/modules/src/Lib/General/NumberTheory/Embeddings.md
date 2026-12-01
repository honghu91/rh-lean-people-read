# Pairing complex embeddings by conjugation

## Conjugate embeddings and roots

### L12 conjugate_ne_self

If a complex embedding $\sigma:E\hookrightarrow\mathbb C$ equals its conjugate, then $\sigma(x)=\overline{\sigma(x)}$ for all $x$. The image lies in $\mathbb R$, giving a real embedding. This contradicts the assumption that $E$ is totally imaginary. [Lean source · Total imaginarity excludes self-conjugate embeddings](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean&view=source#L12)

### L14 prod_embeddings_eq_prod_pairs

Group the complex embeddings of $E$ by their infinite places. For a place $v$, choose its specified representative $\Phi_v$. The previous result makes it distinct from its conjugate $\overline{\Phi_v}$. The criterion for two embeddings to define the same place shows that these are all its representatives. For any function $F$ valued in a commutative monoid, regrouping the finite product over these two-element fibers gives

$$
\prod_{\sigma:E\hookrightarrow\mathbb C} F(\sigma)
= \prod_v F(\Phi_v)\,F(\overline{\Phi_v}).
$$

The additive version replaces finite products by finite sums. [Lean source · Group the product by fibers of the place map](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean&view=source&end=16#L14)

### L19 roots_map_conjugate

Apply $\sigma$ to the coefficients of $P$ and then conjugate. Equivalently, map $P$ into $\mathbb C[X]$ along the conjugate embedding. A nonzero complex polynomial splits over $\mathbb C$. Conjugating all its linear factors replaces each root by its conjugate with the same multiplicity. Thus the multiset of roots of the new polynomial is the image of the original multiset under conjugation. The zero polynomial gives the empty multiset on both sides by definition. [Lean source · Composition of coefficient maps and the multiset of roots](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean&view=source&end=20#L18)
