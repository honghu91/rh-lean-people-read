# The exchange theorem for theta integrals of complementary rank

[The equal-rank constant and removing hyperbolic planes](/proof/notes?file=src%2FNew%2FExchange%2FEqualRankValue.lean#l160-exists_equalrankthetaratio_value) · [Applying exchange to a single theta square](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square)

### L16 exchange_theorem

Let $W,V,V'$ have ranks $n,a,b$, with $a+b=n$ and $a-b=2e$. Let the number $q$ of negative signs of $W$ equal the sum of those of $V,V'$. Assume $2q+2\le n\le 2\mu_v+2q$ at every infinite place. Given rapidly decreasing archimedean data on the $V'$ side, we seek a single rapidly decreasing datum on the $V$ side. For matching residue-ring data, the integrals should differ by a scalar controlled by the product of $L$-values.

Since $a-b=2e$, the rank $n$ is even. Take $k=n/2-q$. The rank bounds give $1\le k\le\mu_v$. Add a hyperbolic plane to $W$ and use the equal-rank ratio theorem to choose archimedean data for which the theta ratio is a nonzero constant $C_0$ independent of the tame character. For this adapted splitting, the theorem for complementary-rank local partners gives another rapidly decreasing datum and a scalar $c$ satisfying

$$
C\,|c|^2=C_0\,\mathrm{lValueProdInt}(\nu,a-n/2).
$$

Here $a-n/2=e\ge0$. The denominator in the integer-exponent version is $1$, so the right-hand side is $C_0\,\mathrm{lValueProd}(\nu,e)$. This product is positive, so $C,c$ are nonzero and the squared modulus of the scalar is given using $C_0/C$. [The equal-rank ratio and exchange for local partners](/proof/notes?file=src%2FNew%2FExchange%2FEqualRankValue.lean#l97-exchange_of_partners "Starts at the first subsection for these definitions or lemmas") · [Lean source · Verify even rank, the constants, and the product of $L$-values](/?file=src%2FNew%2FExchange%2FExchangeTheorem.lean&view=source&end=30#L11)

To apply the local theorem to residue-ring functions, fix a modulus and a tame character. Since the chosen places are disjoint from their conjugates, write the tame character as a local character with split support. The joint reduction map from the product of the local integer rings onto the residue ring is surjective. Reduction of a global integer agrees with its componentwise local reduction. Thus pulling a residue-ring function back along this map gives the same lift as in the theta datum, and it is locally constant. Row and column blocks of invertible completions commute with reduction. On local units the tame character agrees with the residue-ring character, so the support and partner identity both lift along reduction. Substituting these local functions into the previous integral identity gives the exchange formula for every residue-ring pair in the theorem. [Lean source · Construct the reduction and pull back the data and the partner relation](/?file=src%2FNew%2FExchange%2FExchangeTheorem.lean&view=source&end=46#L27)

[Lean source](/?file=src%2FNew%2FExchange%2FExchangeTheorem.lean&view=source&end=46#L16)
