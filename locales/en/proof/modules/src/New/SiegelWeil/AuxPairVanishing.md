# Reflection sums extend auxiliary descent vanishing to all supported data

### L12 AuxPair.exists_atPlace_eq

Specify local general linear group elements at all the chosen places. A split embedding places one such element at its place and determines the conjugate component. The chosen places are pairwise nonconjugate, so the other chosen components are identities. Multiply these single-coordinate lifts to obtain the required finite adelic unitary element, supported on the prescribed level places and their conjugates. [Lean source · Split embeddings and the product of single-place lifts](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=15#L12)

### L20 AuxPair.exists_annihilator_or_congr_inclMatrix

Let $x$ be a local matrix with a left inverse, and let $I_\iota$ be the inclusion matrix. Over the valuation ring choose an invertible column change $b$ such that $P=xb$ is integral and primitive. Then $P$ has an integral left inverse $L$. Set $l=PL-I$. We have $lP=0$, hence $lx=0$. [Lean source · A primitive matrix and its integral annihilator](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=27#L20)

If $\bar l I_\iota=0$, then $\bar P\bar L I_\iota=I_\iota$. Multiply on the left by the row restriction $I_\iota^{\mathsf T}$. This gives a left inverse of $\bar L I_\iota$. The matrix is square, hence invertible. Its integral lift $T=LI_\iota$ is invertible as well. Taking $a=bT$ gives $xa\equiv I_\iota$ entrywise modulo the maximal ideal. [Lean source · A reduced left inverse produces the required column change](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=31#L27)

[Lean source](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=33#L20)

### L37 AuxPair.smul_chosenGLRep_eq

Let $\tau_j$ be the reduction of the compact element, with block $s_j$ on the included indices. At the chosen level $M$ assume $\tau_j I_\iota=I_\iota s_j$. At the twist level $Q$, impose the transposed identity to control the included rows. Take $S$ given by the first-block embeddings of $s_j$ at $M$ and the identity at $Q$. Factor the lift of $S$ out of the compact element. The remaining reduction fixes the included columns at $M$ and is in the prescribed parabolic at $Q$, so acts by the auxiliary-level character. [Lean source · Factoring out the chosen block](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=49#L37)

The definition of the finite group action inserts $\psi_w(\det s_j)$ on each lift at $M$, so expressing the compact action in terms of it introduces the inverse scalars. The level character at $Q$ gives $\psi_w(\det s_j)^{-1}$ as well. Multiply the two contributions to get the stated formula. [Lean source · The level character and finite group scalar](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=49#L41)

### L51 AuxPair.isAutomorphic_star_algFormCoeff

The scalar matrix coefficient of an algebraic form is automorphic. Complex conjugation preserves rational left invariance, right local constancy, and the growth condition, so its conjugate is automorphic as well. [Lean source · Conjugating the automorphic matrix coefficient](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=52#L51)

### L59 AuxPair.descentsVanish_of_reflectionSum

Assume every character at $Q$ is nontrivial and that each tensor of reflection sums with a nonzero row at some place of $M$ annihilates $y$. Suppose descent of the conjugate matrix coefficient vanishes for every $P\otimes\Upsilon$. Descent is continuous and linear in the datum. The finite and infinite spanning lemma reduces data that are vacuum outside $M,Q$ and their conjugates to polynomial data with local coset indicators. Fix the polynomial, output point, and scale $t$. Write $C_z(y)$ for descent with the coset indicator centered at $z$. The conjugate matrix coefficient makes this conjugate-linear in $y$. It suffices to prove each $C_z(y)=0$. [Spanning under the vacuum restriction](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l182-spaceext_integrated) · [Lean source · Reduction from arbitrary test data to coset indicators](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=78#L56)

**Local changes of coset.** At every local place take integral matrices $A_j,B_j$. If $s_j=\overline{1+B_j^{\mathsf T}A_j}$ is invertible, the determinant identity makes $1+A_jB_j^{\mathsf T}$ invertible as well, giving a compact element. Suppose it satisfies the block conditions above and sends the coset of $z$ to that of $q$. Lift the transformations at all places to the finite adelic group. The finite Weil and descent equivariance give

$$
C_q\!\left(\Bigl(\prod_j\psi_j(\det s_j)^{-1}\Bigr)(s_M\cdot y)\right)=C_z(y).
$$

[Lean source · Local updates, the residual group action, and descent equivariance](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=100#L79)

**The auxiliary annihilators.** Let $Z_j$ be the local matrix of the coset center. At $Q$ let $D_j$ scale the nonincluded rows by the uniformizer and the other rows by one, with identity scaling at the other places. Apply the local matrix lemma to $\binom{D_jZ_j}{t_j I}$. The lower block is invertible over the local field and gives a left inverse. For the resulting integral annihilator $l_j$, let $m_{c,j}$ denote row $c$ reduced on the included coordinates of its top block. [Lean source · Augmented matrix and the reduced rows](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=108#L101) · [The local annihilator lemma](#l20-auxpairexists_annihilator_or_congr_inclmatrix)

If every $m_{c,j}=0$, choose $a_j$ making the upper block reduce to the inclusion and the lower block reduce to zero. At the nonincluded rows of $Q$, divisibility by the uniformizer after scaling gives integrality of $Z_j a_j$. Its reduction at $M$ is the inclusion, and its included rows at $Q$ reduce to the identity. Since $t_j a_j\equiv0$, the finite function $\Psi$ obtained from $\Upsilon$ by right translation by the lifted $A$ is constant on cosets of scale $t$ and satisfies $\Psi(z)\ne0$.

For any coset with $\Psi(q)\ne0$, put $Y_j=q_j a_j$. The update $1+(Y_j-I_\iota)I_\iota^{\mathsf T}$ takes the reference center $I_\iota A^{-1}$ to $q$. Its included block at $M$ is the identity and the product of determinant weights at $Q$ is $\Psi(q)$. The scalar in the coset identity is the inverse. Conjugate-linearity of $C_q$ in $y$ conjugates the inverse back to the determinant weight. Hence $\Psi(q)C_q(y)$ is the common reference descent value, equal also to $\Psi(z)C_z(y)$. The nonzero cosets are finite in number and include $z$. Descent of $\Psi$ vanishes by the assumption for $\Upsilon$ and translation equivariance. Its sum of equal terms is zero, so $\Psi(z)\ne0$ gives $C_z(y)=0$. [Lean source · Standard support, coset decomposition, and the constant weighted values](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=139#L109)

If some $m_{c,j}\ne0$, choose that row $c$. Split the row of $l_j$ into an upper part $u_j$ and a lower part $v_j$, so $u_jD_jZ_j=-t_jv_j$. Lift any residual column $x$ to an integral column $\tilde x$ and use the update $1+I_\iota\tilde x\,u_jD_j$. It changes the center to $Z_j-t_j I_\iota\tilde x\,v_j$, which stays in the same coset. The included block reduces to $s_j=I+x m_{c,j}$. At $M$ the update has image in the included rows. At $Q$, the scaling $D_j$ makes its nonincluded columns vanish after reduction. These give the two block conditions in the coset identity.

If the nonzero row occurs at $M$, sum over all invertible updates of this form in every $M$ factor, using identity updates at $Q$. Each term weighted by the determinant character gives the same $C_z(y)$ by the coset identity. The count is positive because the identity update is available. The tensor of reflection sums annihilates $y$, so that positive count times $C_z(y)$ is zero. Thus $C_z(y)=0$. [Lean source · Rank-one updates and annihilation by the reflection sums](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=152#L140)

If the place is in $Q$, choose a residue-field unit $u$ with $\psi_j(u)\ne1$. Take a coordinate $b$ with $m_{c,j,b}\ne0$. Give $x$ its only nonzero entry $(u-1)/m_{c,j,b}$ at $b$, so $\det(I+x m_{c,j})=u$. Take identities at all other places. The input in the coset identity is scaled by $\psi_j(u)^{-1}$, and conjugate-linearity gives $\psi_j(u)C_z(y)=C_z(y)$. Thus $C_z(y)=0$. Vanishing on every coset proves the stated descent vanishing. [Lean source · A nontrivial scalar at a twist place](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=158#L153)

[Lean source](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=158#L59)
