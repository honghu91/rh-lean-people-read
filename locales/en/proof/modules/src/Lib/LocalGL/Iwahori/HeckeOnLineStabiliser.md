# The stabilizer of the first coordinate line and its Hecke operator

### L17 exists_clear_first_row

Suppose $g$ lies in the integral subgroup preserving the first coordinate line over the residue field. The reduction is an invertible block upper-triangular matrix, so the top left entry of $g^{-1}$ is a unit. Obtain $u$ by replacing the first row of the identity with the first row of $g^{-1}$ divided by that entry. The new row starts with $1$ and its other entries are integral. The reduction is upper unitriangular, giving $u$ in the pro-$p$ Iwahori. The first row of $ug$ is $(g^{-1})_{00}^{-1}$ times the first row of the identity, so all its off-diagonal entries vanish. [Lean source · constructing $u$ from the normalized first row of the inverse](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=21#L15)

### L25 parahoricEigenspace

For the block parahoric $P_f$ and a complex-valued function $c$, take the subspace

$$
\{y:\rho(i)y=y\ (i\in I),\quad \rho(k)y=c(k)y\ (k\in P_f)\}.
$$

This is the intersection of the fixed space of the pro-$p$ Iwahori with the solutions of all the scalar equations. The equations are homogeneous and linear, so the intersection is still a subspace. [Lean source · fixed vectors and scalar equations](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=26#L23)

### L31 heckeCoset_mem_parahoricEigenspace

Let $P$ be the integral subgroup preserving the first coordinate line over the residue field and $I$ the pro-$p$ Iwahori. Fix a smooth representation and a uniformizer $\varpi$, and set $t=\operatorname{diag}(\varpi,1,\ldots,1)$. Suppose $y$ is fixed by $I$ and $\rho(k)y=\chi(k_{00})y$ holds for every $k\in P$. We show that the Hecke operator for $I t I$ preserves these two conditions. The conclusion holds immediately for the zero vector.

If $y\ne0$, then $P$ acts on the line $\mathbb C y$. The stabilizer $S$ of $y$ is normal in the parahoric and contains $I$. Smoothness makes $S$ open and hence closed in the compact group $P$, so it too is compact. Let $P_I,P_S$ denote the corresponding normalized averages. For $k\in P$, normality makes $\rho(k)P_S\rho(t)y$ fixed by $S$, and thus by $I$, so we can apply $P_I$ without changing it. It suffices to calculate $P_I\rho(kht)y$ inside the average over $h\in S$. [Lean source · normal stabilizer and insertion of the $I$-average](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=43#L34)

Use $u\in I$ to clear the off-diagonal entries in the first row of $kh$, and put $p=ukh$. Since $P_I\rho(u)=P_I$ for the normalized average, replacing $kh$ by $p$ does not change the result. Conjugation to $t^{-1}pt$ divides the first row off-diagonal entries by $\varpi$, multiplies the first column off-diagonal entries by $\varpi$, and leaves the diagonal unchanged. The entries being divided are zero, so $t^{-1}pt\in P$ and its top left entry is still $p_{00}$. Thus $\rho(t^{-1}pt)y=\rho(p)y=\rho(k)y$. The last equality uses that $h$ and $u$ fix $y$ and that $k$ acts on this vector by a scalar. Each integrand is therefore $P_I\rho(t)\rho(k)y$, giving [The first-row elimination lemma](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean#l17-exists_clear_first_row)

$$
\rho(k)P_S\rho(t)y=P_I\rho(t)\rho(k)y.
$$

Taking $k=1$ gives $P_S\rho(t)y=P_I\rho(t)y$. Substituting this back shows that the averaged vector transforms by the original $\chi(k_{00})$ and is fixed by $I$. On $I$-fixed vectors the Hecke operator equals $q^{N-1}P_I\rho(t)$, so it too preserves the required space. [Lean source · conjugation after clearing the first row](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=51#L43) · [Hecke sum and normalized average for the first-coordinate uniformizer](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l64-heckecoset_mulsingle_zero_eq)

[Lean source](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=51#L31)
