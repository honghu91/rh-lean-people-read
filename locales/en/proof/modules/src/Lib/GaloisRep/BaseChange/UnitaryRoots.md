# The Hasse principle for unitary groups and roots of twisted norms

### L19 exists_star_principalIdele_mul_eq

Assume $w=x\bar w$. Choose $z$ with $z+x\bar z\ne0$. For $x\ne-1$ use $z=1$, and for $x=-1$ take $z\ne\bar z$. Put $y=\overline{z+x\bar z}$, a nonzero field element defining a principal idele. Conjugating the hypothesis gives $\bar xw=\bar w$, so $yw=\bar zw+z\bar w$, which equals its own conjugate. [An element moved by CM conjugation](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l113-exists_isunit_sub_star) · [Lean source · A principal idele making the product self-adjoint](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=22#L19)

### L27 IsStep.exists_selfAdjoint_of_norm

Let $E'/E$ be an extension step, let $L=E'[x]$ be CM, let $g\in\operatorname{Gal}(L/E)$ fix $x$, and let the finite idele $u$ belong to normKer. Put $K=L^{\langle g\rangle}$. This is CM because conjugation on $L$ preserves $K$ and gives complex conjugation under every complex embedding. The extension $L/K$ is cyclic and $x\in K$. After inclusion into $L$, the finite idele norm $N_{L/K}$ is the product over powers of $g$. Thus the hypothesized twisted norm equation and injectivity give $N_{L/K}(u)=x\,\overline{N_{L/K}(u)}$. Multiply by a principal idele $y$ to make it self-adjoint. The CM norm decomposition then writes $yN_{L/K}(u)=a\,w\bar w$ with $a\in K^\times$ and $w$ a finite idele of $K$. [Making an adele self-adjoint by a principal idele](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l19-exists_star_principalidele_mul_eq) · [CM norm decomposition of a self-adjoint idele](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm)

The character $\mu$ is trivial on principal ideles and kills $N_{L/E}(u)$ by hypothesis. Take the norm of the preceding equation to $E$. Transitivity of the norm and compatibility with conjugation show that $\mu$ kills $N_{K/E}(w)\overline{N_{K/E}(w)}$. The norm criterion for the extension step makes $N_{K/E}(w)$ a principal idele times a norm from $E'/E$. Use the Artin characters for the cyclic extensions $E'/E$ and $L/K$. Restriction of the Artin element of $w$ gives the Artin element of $N_{K/E}(w)$ at the base, so it fixes $E'$. It also fixes $K$ and hence $x$. Since $E'[x]=L$, it fixes $L$ and the second character takes value one at $w$. The Artin norm criterion yields $w=b\,N_{L/K}(s)$ with $b$ principal. [Norm criterion for an extension step](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l60-isstep) · [Compatibility of the Artin map with norms](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l169-artinmap_adelenorm) · [Norm criterion from an Artin character](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l62-char_artinmap_eq_one_iff)

Substitution gives $N_{L/K}(s\bar s/u)$ as the principal idele of $k=y/(a b\bar b)$. Thus $k$ is a local norm at every finite place. The total positivity condition holds because $K$ is totally imaginary. The Hasse norm theorem gives $z\in L^\times$ with $N_{L/K}(z)=k$. The idele $z/(s\bar s/u)$ now has norm $1$. Hilbert 90 for finite ideles gives an invertible $c$ with $(zu/(s\bar s))g(c)=c$, so $\bar c\,zu\,g(c)=\bar c\,s\bar s\,c$ equals its conjugate. [Hasse norm theorem](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l46-hasse_norm) · [Hilbert 90 for finite ideles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l166-hilbert90_finite_idele) · [Lean source · A self-adjoint product from a norm condition](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=61#L27)

### L70 aeval_radical_charpoly

Put $B=\operatorname{rad}(\operatorname{charpoly}M)(M)$. The characteristic polynomial divides a power of its radical, so Cayley–Hamilton gives nilpotence of $B$. Since $M$ is normal, $B$ commutes with $B^\ast$. Thus $B^\ast B$ is nilpotent and has trace zero. Under a complex embedding of the CM field, the adjoint becomes conjugate transpose, and $\operatorname{tr}(B^\ast B)$ is the sum of the squared moduli of the entries. Each entry vanishes, so injectivity of the embedding gives $B=0$. [Lean source · The radical of the characteristic polynomial annihilates a normal matrix](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=77#L70)

### L83 galois_descent_prime

The Galois group has order the prime extension degree, so the nonidentity element $\sigma$ generates it. An element fixed by $\sigma$ is fixed by every power and hence belongs to the fixed field of the whole group, the image of $E$. [Enumeration of the Galois group by powers](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l90-bijective_pow_gal) · [Lean source · Descent in a prime-degree extension](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=84#L83)

### L88 adeleMap_galois_descent

The Galois group is generated by $\sigma$, and $\mathrm{adeleMap}$ respects powers. Thus $x$ fixed by the generator is fixed by the whole group. The fixed-point criterion for finite adeles puts it in the image of the finite adeles of $E$. [Galois fixed points of the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l150-mem_range_finadeleincl_iff) · [Lean source · Descent of a fixed finite adele](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=90#L88)

### L96 U.hasse_principle_coboundary

Suppose $E$ is stably unramified, $E'/E$ is Galois of prime degree, and $\sigma\ne1$. Let the rational unitary matrix $s$ have twisted norm one and satisfy $s=u\sigma(u)^{-1}$ on the finite adeles for unitary $u$. Apply general linear Hilbert 90 to the norm-one condition, getting $g\in\mathrm{GL}_n(E')$ with $s\sigma(g)=g$. Substitute the adelic expression for $s$ to see that $u^{-1}g$ is fixed by $\sigma$. Descend the entries and then the invertible matrix to $y\in\mathrm{GL}_n(\mathbb A_{E,f})$. Taking Gram matrices in $s\sigma(g)=g$ and using unitarity of $s$ shows that $g^\ast g$ is also fixed by $\sigma$. It descends to an invertible Hermitian matrix $J$ over $E$. [Descent of a Galois-fixed finite adele](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l88-adelemap_galois_descent) · [Descent of an entrywise fixed invertible matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l45-exists_gl_map_eq_of_fixed) · [Fixed field of the generator in prime degree](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l83-galois_descent_prime)

At each infinite place, the image of $g$ under the corresponding complex embedding exhibits $J$ as isometric to the standard form. On the finite adeles, $y$ extends to $u^{-1}g$. Since $u$ is unitary, the Gram matrix is the image of $J$. Injectivity of the adelic inclusion makes this a finite adelic isometry given by $y$. Landherr's theorem now supplies $l\in\mathrm{GL}_n(E)$ with $l^\ast Jl=I$. Right-multiplying $g$ by $l$ gives a unitary matrix. Since $\sigma$ fixes $l$, it still satisfies $s\sigma(gl)=gl$. [Landherr's local-to-global theorem for Hermitian forms](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean#l82-spacelandherr) · [Lean source · Rational splitting of the unitary cocycle](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=118#L96)

### L125 Unitary matrices are normal

The adjoint of a unitary matrix $\gamma$ is its inverse and therefore commutes with $\gamma$. This is normality. [Lean source · Normality of a unitary matrix](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source#L125)

### L129 U.isRootQuotient_conj

From $\gamma c=c\gamma'$ we have $z(\gamma)=cz(\gamma')c^{-1}$ by polynomial evaluation. Since $c$ is unitary, taking the adjoint gives conjugation by $c$ again. Conjugate $a\,z(\gamma')^\ast=z(\gamma')$ by $c$ to get the required equation. [Lean source · Root quotients under unitary conjugation](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=131#L129)

### L133 U.isRootQuotient_map

Apply $f$ entrywise to the root-quotient equation. Polynomial matrix evaluation commutes with mapping coefficients, and $f$ commutes with conjugation, so the adjoint commutes with the map as well. [Lean source · Root quotients under a conjugation-preserving map](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=134#L133)

### L136 U.existsUnique_isRootQuotient

Write $Z=z(\gamma)$. Invertibility of $Z$ gives invertibility of $Z^\ast$, so the root-quotient equation determines $a=Z(Z^\ast)^{-1}$ uniquely. Because $\gamma$ is unitary, every such $Z$ commutes with its adjoint. Direct multiplication gives $a^\ast a=I$, so the unique matrix is unitary and satisfies the relation. [Lean source · The root quotient exists and is unique](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=139#L136)

### L141 IsRootQuotient.mul

Write $Z=z(\gamma)$ and $W=w(\gamma)$. The matrices $W$ and $Z^\ast$ commute because they are polynomials in $\gamma$ and $\gamma^\ast=\gamma^{-1}$, respectively. From $yW^\ast=W$ and $xZ^\ast=Z$ we obtain $xy(ZW)^\ast=xWZ^\ast=xZ^\ast W=ZW$. This is the root-quotient condition for the product. [Lean source · Multiplication of root quotients](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=142#L141)

### L144 IsMatchingPair.mul

Let $u,v$ be orthogonal self-adjoint idempotents. Suppose the two pairs match at levels $K,L$ with the same twist, base change map, and determinant subgroup. Each factor is invariant under twisted conjugation by $K\cap L$, so the product is invariant. The support of a product is contained in both supports. Thus each relevant $\sigma$-fixed $P$ meets both matching hypotheses, which supply root polynomials $z,w$.

Use the polynomial $zw$. Since $uv=0$, we have $(1-u)(1-v)=1-(u+v)$. Multiply the two relations on the complementary idempotents to get the complement condition for the product. Determinants multiply under matrix evaluation and remain in the unit subgroup $D$. The norm commutes with polynomial multiplication, and root quotients multiply.
\[
 (1+u(\gamma-1))(1+v(\gamma-1))=1+(u+v)(\gamma-1),
\]
This gives the twisted norm-root relation for $u+v$. [Multiplication of root quotients](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l141-isrootquotientmul)

If $a$ is a root quotient of $(u+v)zw$, multiply the relation by the self-adjoint idempotents $u,v$ separately. The relations $u^2=u,v^2=v,uv=0$ and the complement conditions give $u zw=u z$ and $v zw=v w$, so $a$ is a root quotient for both restricted polynomials. When $a$ satisfies the twisted norm condition, the two original matching conditions give two value equalities. Their product gives the required one. If the product function is nonzero at $\delta$, both factors are nonzero there and the two coset conditions give $a^{-1}\delta\in K\cap L$. [Lean source · The product of matching pairs](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=153#L144)

### L155 IsRootQuotient.twistedNorm_eq_mul

Write $N_q$ for the length-$q$ twisted norm, and put $D_q=N_q(c)N_q(a^{-1}c)^{-1}$. Induct on $q$ to prove that $N_q(z)(\gamma)$ is invertible and has root quotient $D_q$. At zero both are identities. In the next step, apply $\sigma$ to the old quotient, conjugate it back by $c$ using $\gamma c=c\,\sigma(\gamma)$, then multiply by the root quotient $a$ of $z$. The map, conjugation, and multiplication rules give the new quotient $c\sigma(D_q)c^{-1}a$. The successor identity $N_{q+1}(c)=c\sigma(N_q(c))$ and the same identity for $a^{-1}c$ give exactly $D_{q+1}$. Conjugation also writes the polynomial value as a product of invertible factors. At $q=p$, uniqueness identifies $D_p$ with the hypothesized root quotient $\gamma$, yielding $N_p(c)=\gamma N_p(a^{-1}c)$. [Conjugation of root quotients](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l129-uisrootquotient_conj) · [Existence and uniqueness of root quotients](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l136-uexistsunique_isrootquotient) · [Lean source · Twisted norm and root quotient compatibility](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean&view=source&end=162#L155)
