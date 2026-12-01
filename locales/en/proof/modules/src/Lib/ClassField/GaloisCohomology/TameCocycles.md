# Detection and local length of tame cocycles

### L25 localCocycles

Take $S$ to be all finite places. The Selmer module retains the cocycle condition, local constancy, and the relations $L$. Restriction along the inclusion of the decomposition group is linear. Its image on this Selmer module is the local cocycle module. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=26#L25)

### L32 affineAction

Since $\rho(g)$ is invertible, $v\mapsto c(g)+\rho(g)v$ is a permutation given by an invertible linear transformation followed by translation. Applying $h,g$ in that order gives $c(g)+\rho(g)c(h)+\rho(gh)v=c(gh)+\rho(gh)v$ by the cocycle identity. Also $c(1)=0$, so this is a group action. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=33#L32)

### L36 cocycle_apply_inv

Evaluate the cocycle identity at two identity elements and cancel to obtain $c(1)=0$. Expanding $g^{-1}g=1$ gives $c(g^{-1})+\rho(g^{-1})c(g)=0$. Rearrange to get the formula. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=37#L36)

### L44 tame_affineAction

Restrict the affine action of L32 to inertia. By local constancy, $c(g)=c(1)=0$ for $g$ sufficiently close to $1$. The hypothesis gives $\rho(g)=1$ on inertia sufficiently close to the identity, so the kernel of the affine action on inertia is open. For an inertia element $g$, the linear part of $g^m$ is the identity, so its affine action is a translation. The $\ell^M$-th iterate of that translation is the identity because $\ell^M$ kills $B$. Thus all affine images of inertia have $m\ell^M$-th power equal to the identity.

By the tame inertia lemma and the fact that $m\ell^M$ is a unit at $A$, the affine action of $\gamma$ is a power of the affine action of the chosen tame generator. If $c$ vanishes on the generator, the generator fixes the vector $0$, and every power also fixes $0$. Thus $c(\gamma)=0$. The same inertia lemma gives $F(\phi)F(\gamma)F(\phi)^{-1}=F(\gamma)^k$, where $F$ is the affine action and $\phi$ is a $k$-Frobenius. Since $k\equiv1\bmod m\ell^M$, the right side is $F(\gamma)$, and the two affine actions commute. [`tame_inertia`](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l254-isplaceovertame_inertia) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=50#L44)

### L55 length_localCocycles_le

Let $Z$ be the local cocycle module and let $Z_0$ consist of cocycles vanishing at the tame generator. Evaluation embeds $Z/Z_0\hookrightarrow B^n$. For a restricted cocycle in $Z_0$, choose a global representative $c$. By L44, $c$ vanishes on inertia at $A$. Choose any arithmetic Frobenius $\phi$. Both $\gamma$ and $\phi^{-1}\gamma\phi$ are in inertia, so the cocycle identity applied to $\gamma\phi$ and $\phi(\phi^{-1}\gamma\phi)$ gives respective values $\rho(\gamma)c(\phi)$ and $c(\phi)$. Hence $c(\phi)$ belongs to $\ker(\rho(\gamma)-1)$. This value depends only on the restriction. If it vanishes, the zero set of the cocycle is an open subgroup and hence closed. It contains inertia and Frobenius, so it contains the entire decomposition group. Evaluation at Frobenius thus embeds $Z_0$ in $\ker(\rho(\gamma)-1)$. Add the lengths of the submodule and quotient and apply the two injections to obtain the bound. [Detection of the decomposition group by inertia and Frobenius](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l193-isplaceoverdecompgroup_le) · [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=62#L55)

### L69 exists_conj_side_detects

If $v=P$, use the identity side and $A'=A$. Selmer membership gives a locally constant cocycle, and $\rho$ is trivial on this inertia group. Since $P$ lies away from $\ell$, $\ell^M$ is a unit at $A$, so L44 applies with $m=1$. Vanishing at the generator gives vanishing of $c$ on inertia at $A$. To transfer this to any place above $v$, conjugate its inertia element $g$ to $s g s^{-1}$ in inertia at $A'$. Since $\rho(g)=1$ and $c(s g s^{-1})=0$, expand $g s^{-1}=s^{-1}(s g s^{-1})$ in both ways to get $c(g)+c(s^{-1})=c(s^{-1})$, hence $c(g)=0$. If it also vanishes at Frobenius, the open subgroup of zeros contains the decomposition group at $A'$ by `decompGroup_le` as in L55.

If $v=\bar P$, take the conjugate side and the conjugate place $A'=\bar A$. Let $\theta$ be the automorphism induced by complex conjugation. By L36, vanishing at $(\theta\gamma)^{-1}$ is equivalent to vanishing at $\theta\gamma$. Apply L44 at the original place $A$ to $c\circ\theta$ and $\rho\circ\theta$. The action on inertia is trivial because $\theta$ carries that inertia group to inertia at $A'$. Thus $c$ vanishes on inertia at $A'$, and conjugating as above treats all places above $v$. If $c((\theta\phi)^{-1})=0$, then L36 gives $c(\theta\phi)=0$, and $\theta\phi$ is arithmetic Frobenius at the conjugate place. The same decomposition group argument applies. [Lean source](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean&view=source&end=84#L69)
