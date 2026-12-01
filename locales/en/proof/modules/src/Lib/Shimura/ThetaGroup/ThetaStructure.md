# Rigidity of theta coordinates and torsion of liftable translations

### L16 IsTranslationLift.mul

Compose the two lifts by the composition lemma for section lifts. On the base, the composite of the translations is translation by $z+w$, by associativity of addition. On sections the composite is $\Phi\Psi$. [Composition of section lifts](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l171-issectionliftcomp) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=17#L16)

### L19 IsTranslationLift.pow

Induct on $k$. For $k=0$ use zero translation and the identity lift, given by pulling sections back along the identity. For the step, compose the previous lift with $\Phi$ and use multiplication of translation lifts and $(k+1)z=kz+z$. [Pulling back sections gives a lift](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l162-issectionlift_pullsections) · [Multiplication of translation lifts](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l16-istranslationliftmul) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=20#L19)

### L22 exists_isTranslationLift_iff

A section lift makes the Picard class of the pullback by translation equal to the original class. Conversely, over a local base ring, equality of classes gives a section lift. Expanding the Picard pairing and using commutativity of addition identifies this class equality with vanishing of the pairing of the translation point with the identity morphism. [Preservation of the Picard class by a section lift](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l125-issectionliftpicclass_eq) · [A section lift from equality of Picard classes](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l140-exists_issectionlift) · [Definition of the Picard pairing](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l109-picpairing) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=25#L22)

### L30 IsThetaStructure

Require $c_s(-t)=c_t(s)$. For every $m\in\mathbb Z^\times$ and $s\in H$, the map $x\mapsto mx+\eta(s)$ must admit a lift sending $X_t$ to $c_s(t)X_{m(s+t)}$. Also require $X_s=X_0$ for $s\in L_g$, invertibility of $|H|$ in $R$, and $\sum_{l\in L_g}c_s(l)^2=0$ for every $s\notin L_g$. [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=37#L30)

### L46 IsThetaStructure.pull_eq_of_intertwines

Set $P=\sum_{l\in L_g}U(-l)$. Apply $U(t)$ to $X_l=X_0$ and multiply by $c_t(-l)$ to get $X_{t+l}=c_t(-l)X_t$. If $t\notin L_g$, use the same identity for $-l$ and use $c_{-l}(t)=c_t(l)$. This gives $PX_t=(\sum_{l\in L_g}c_t(l)^2)X_t=0$. If $t\in L_g$, then $X_t=X_0$ and each $U(-l)X_0=X_{-l}=X_0$. In both cases $PX_t$ is in $RX_0$. The coordinate sections span, so the entire image of $P$ is in that submodule.

Let $v=T(X'_0)$. Intertwining gives $U(-l)v=T(X'_{-l})=v$, so $Pv=|L_g|v$. Since $|L_g|\mid |H|$ and $|H|$ is invertible, so is $|L_g|$, giving $v=aX_0$. Intertwining and $c_s(0)=1$ now give $T(X'_s)=aX_s$ for all $s$. The coordinate criterion for a section lift then yields $f^*N'=N$. [The coordinate criterion for a section lift](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l145-issectionliftpull_eq_of_coordsection) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=54#L46)

### L62 IsThetaStructure.pull_eq_of_picClass_eq

Equality of Picard classes gives a section lift $T$. Take $U(m,s)$ and $U'(m,s)$ from the two theta structures. Since $f$ is additive and sends $\eta(s)$ to $\eta'(s)$, the maps $TU'(m,s)$ and $U(m,s)T$ lift the same morphism. Global functions on $A$ are constant, so the lifts differ by a unit scalar. Write $TU'(m,s)=b(m,s)U(m,s)T$. [Two lifts of the same morphism differ by a unit](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l180-issectionliftexists_eq_smul)

Compute `U(1,2s) U(-1,0) U(1,s) = U(1,s) U(-1,0)` on the coordinate sections. Both sides send $X_t$ to a multiple of $X_{s-t}$. By $c_s(-t)=c_t(s)$ and the character law in the argument, $c_{2s}(-s-t)=c_{s+t}(s)^2=c_s(-s-t)^2=c_s(-t)^2$. The last equality uses $c_s(-s)=c_s(s)$ and $c_s(-s)c_s(s)=1$. Multiplying by $c_s(t)$ gives $c_s(-t)$, the coefficient on the right. The coordinates span, so the operator identity holds. Using the scalar comparison from above gives
$$
TU'(1,s)U'(-1,0)v
=U(1,2s)TU'(-1,0)U'(1,s)v .
$$
After moving $T$ through the lifts, both sides carry the same unit scalar $b(1,s)b(-1,0)$. Take $v=X'_{-s}$. Since $c'_0(t)=1$, the common factor is the unit $c'_s(s)=c'_s(-s)$. Cancel it to get $T(X'_{2s})=U(1,2s)T(X'_0)$. The order $|H|$ is odd, so multiplication by $2$ on $H$ is bijective. The intertwining identity holds for every index, and the coordinate criterion gives the result. [Determining the pulled-back system from intertwining](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l46-isthetastructurepull_eq_of_intertwines) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=74#L62)

### L82 IsThetaStructure.card_nsmul_eq_zero_of_lift

Let $n=|H|$ and let $U(s)$ be the theta lift of $\eta(s)$. Since $ns=0$ and $\eta$ is additive, composition and powers of translation lifts show that $\Psi^n$ and $(\Psi U(s))^n$ both lift translation by $ny$. Global functions are constant, and the lifts differ by a unit scalar. Thus $\Psi^n$ commutes with $\Psi U(s)$. Apply this to $X_0$, use $U(s)X_0=X_s$ and $\Psi^n\Psi=\Psi\Psi^n$, and cancel by injectivity of $\Psi$ to obtain $\Psi^n X_s=U(s)\Psi^n X_0$. [Powers of translation lifts](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l19-istranslationliftpow) · [Two lifts of the same morphism differ by a unit](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l180-issectionliftexists_eq_smul)

Apply the coordinate intertwining criterion to $\Psi^n$. Translation by $ny$ pulls back the linear system $N$ to $N$. Since $N$ gives a projective embedding, its extensionality criterion makes the translation the identity. Evaluation on the section $y$ gives $y+ny=y$. Cancelling $y$ gives $ny=0$. [Determining the pulled-back system from intertwining](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l46-isthetastructurepull_eq_of_intertwines) · [Extensionality for morphisms into a projective embedding](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l16-linebundleisprojembeddingext) · [Lean source](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=89#L82)
