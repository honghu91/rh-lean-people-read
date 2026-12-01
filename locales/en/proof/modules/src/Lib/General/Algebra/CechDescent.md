# Diagram chases in long exact sequences and Čech descent

### L14 LongExactSeq

Take three families of abelian groups $A_n,B_n,C_n$ with maps $f_n:A_n\to B_n$, $g_n:B_n\to C_n$, and connecting maps $\delta_n:C_n\to A_{n+1}$. Require $f_0$ to be injective and the image of each arrow to equal the kernel of the next in all three positions. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=21#L14)

### L25 LongExactSeq.Hom

Specify additive maps $a_n,b_n,c_n$ between the terms in the same degrees. The three fields require commutativity of the squares for $f_n,g_n,\delta_n$, with $a_{n+1}$ used in the connecting square. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=29#L25)

### L33 LongExactSeq.rotate

Insert a zero group at the beginning. The new terms in degree $n$ are $C_{n-1},A_n,B_n$, with $C_{-1}=0$. The first arrow is inclusion of the zero group. Exactness at $A_0$ follows from injectivity of $f_0$, and the remaining exactness conditions are those of the original sequence. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=35#L33)

### L37 LongExactSeq.Hom.rotate

After rotation the first component in degree zero is the unique map of zero groups, and in other degrees it is $c_{n-1}$. The other two components are $a_n,b_n$. The new initial square is automatic. The other squares use commutativity for the original connecting, first, and second arrows, respectively. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=38#L37)

### L48 BijectiveUpTo

In degree $n$, require injectivity of $f_n$ if $2n<r$ and surjectivity if $2n+1<r$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source#L48)

### L50 forall_bijective_iff_bijectiveUpTo

Bijectivity of every $f_n$ gives the conditions for every $r$. Conversely, for fixed $n$ take $r=2n+2$ to impose both conditions. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=51#L50)

### L53 BijectiveUpTo.congr

The commutative square gives $b_n\circ f_n=g_n\circ a_n$. Since $a_n,b_n$ are bijective, both injectivity and surjectivity are equivalent degree by degree. This preserves every threshold condition. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=56#L53)

### L58 Comparison.bijective_iff_of_comm_sq

The square gives $f'\circ g=g'\circ f$. Composition with the bijections $g,g'$ preserves and reflects bijectivity, so canceling $g,g'$ proves that the two remaining maps are bijective together. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=60#L58)

### L62 LongExactSeq.exact_of_shortComplex_exact

Use ab_exact_iff_function_exact in abelian groups to express categorical exactness as equality of the image and kernel. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=63#L62)

### L67 LongExactSeq.contravariant

Take the long exact Ext sequence in the first variable, using $\operatorname{Ext}^n(-,F)$ on the quotient, the middle term, and the subobject, in that order. The first two arrows are H.map, and the connecting arrow is left Yoneda composition with the extension class. In degree zero, the quotient arrow is an epimorphism, giving injectivity by precomp_mk₀_injective_of_epi. The three exactness conditions are contravariant_sequence_exact₂', contravariant_sequence_exact₁', and contravariant_sequence_exact₃', expressed for additive groups. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=71#L67)

### L75 LongExactSeq.covariant

In the second variable apply $\operatorname{Ext}^n(N,-)$, in order from the subobject to the middle term to the quotient. The first two arrows are pushforwards, and the connecting arrow composes on the right with the extension class. The subobject inclusion is a monomorphism, so postcomp_mk₀_injective_of_mono gives the initial injection. The three exactness conditions follow from covariant_sequence_exact₂', covariant_sequence_exact₃', and covariant_sequence_exact₁'. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=78#L75)

### L80 LongExactSeq.Hom.bijective_succ_family

If every image of $x\in A_{n+1}$ under $a_i$ is zero, write $x=\delta(w)$ by surjectivity of $\delta$. Each $c_i(w)$ is killed by $\delta_i'$, so it is $g_i'(v_i)$ by exactness. Surjectivity of $b$ to the product gives one $z$ with all images $v_i$. Commutativity and injectivity of $c$ to the product give $w=g(z)$, hence $x=0$. For surjectivity, take a family of target elements in $A_{n+1}'$. Lift each along $\delta_i'$ and then lift the resulting family along $c$ to one $w$. Commutativity gives $\delta(w)$ as a preimage of the given family. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=85#L80)

### L87 LongExactSeq.Hom.eq_zero_of_delta_eq_zero

From $\delta(x)=0$ write $x=g(z)$. Commutativity and $c(x)=0$ give $g'(b(z))=0$, so $b(z)=f'(w')$ by exactness. Lift $w'$ to $w$ along the surjection $a$. Commutativity and injectivity of $b$ give $z=f(w)$, so $x=gf(w)=0$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=89#L87)

### L91 LongExactSeq.Hom.exists_preimage_mod_f

By commutativity and the given matching images of the two elements, $a_{n+1}(\delta x)=\delta'(c x)=\delta'g'y=0$. Injectivity gives $\delta x=0$, so exactness gives $z$ with $gz=x$. The commutative square gives $g'(y-bz)=0$. By exactness choose $w$ with $y-bz=f'w$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=94#L91)

### L96 LongExactSeq.Hom.exists_preimage

Use exists_preimage_mod_f to get $y=bz+f'w$ and $gz=x$. Lift $w$ to $w_0$ along $a_n$ and take $z+f w_0$. Its image under $b$ is $y$, while $gf=0$ leaves its image under $g$ equal to $x$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=99#L96)

### L105 LongExactSeq.Hom.four_lemma

Suppose $2n<r$ and $x$ satisfies $a_nx=0$. Injectivity of $b_n$ gives $f_nx=0$. At $n=0$, use injectivity of $f_0$. For $n>0$ use eq_zero_of_delta_eq_zero on the segment $B_{n-1}\to C_{n-1}\to A_n\to B_n$. The threshold conditions give surjectivity of $b_{n-1}$ and injectivity of $c_{n-1}$, so $x=0$.

Suppose $2n+1<r$. For $y\in A_n'$ first lift $f_n'y$ by surjectivity of $b_n$. Apply exists_preimage to $C_{n-1}\to A_n\to B_n\to C_n$. The inequality $2n<r-1$ gives injectivity of $c_n$, and the thresholds give surjectivity of $c_{n-1}$. In degree zero the preceding term is a zero group and surjectivity there is automatic. This produces a preimage of $y$ under $a_n$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=109#L105)

### L111 LongExactSeq.Hom.five_lemma

If $b,c$ are bijective in every degree, use four_lemma for every $r$ to obtain bijectivity of $a$. If $a,c$ are bijective in every degree, rotate the long exact sequences and their morphism twice. The new second and third families are the shifted $c$ and $a$, with the added zero terms still bijective. Applying four_lemma now makes the shifted $b$ bijective in every degree. In particular $b_n$ is bijective in its shifted degree $n+1$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=115#L111)

### L123 LongExactSeq.f_injective_of_g_surjective

At $n=0$ use $L.\mathrm{injective\_f}$. If $n=m+1$, surjectivity of $g_m$ and $\delta_mg_m=0$ make $\delta_m$ the zero map. Then $\ker f_n=\operatorname{im}\delta_m$ proves injectivity of $f_n$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=125#L123)

### L127 Comparison.pull_hom_contravariant

Expand the comparison into restriction, coefficient pushforward, and source pullback. The two squares for the morphism $\tau$ of short exact sequences give commutativity for $f,g$. The connecting arrow is left Yoneda composition with the extension class. Restriction preserves extension classes, so ShortExact.extClass_naturality and associativity give the connecting square. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=129#L127)

### L131 Comparison.pull_hom_covariant

Use comparison pullback for the fixed source map $\alpha$ and each of the three coefficient arrows. The two squares for the sequence morphism $\tau$ give the first two identities. For the connecting square apply ShortExact.extClass_naturality to move the extension class across the matching coefficient arrow, then use Yoneda associativity. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=133#L131)

### L135 isCohomEquiv_iff_subsingleton

In the contravariant long exact sequence the pullback along $S.f$ is $g_n$. If every $g_n$ is bijective, their surjectivity implies that every $\delta_n=0$. Exactness then makes $f_n$ injective in every degree, including the initial injection in degree zero. Injectivity of the pullbacks makes the image of $f_n$ zero, so each $\operatorname{Ext}^n(S_3,F)$ is zero. Conversely, if these groups vanish, the terms on both sides of $g_n$ are zero and exactness makes $g_n$ bijective. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=138#L135)

### L142 isCohomEquiv_quotient_of_acyclic

In the contravariant long exact sequence, suppose all Ext groups of $S_1$ vanish. The term after the map from $S_3$ to $S_2$ is zero, as is the image of the preceding term from $S_1$ in positive degrees. Exactness makes that map surjective and injective. In degree zero use the initial injection. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=144#L142)

### L152 IsClosedClass

A closed class contains every object whose identity is zero. For a short exact sequence with kernel term in the class, require the middle term to belong exactly when the quotient does. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=153#L152)

### L155 IsClosedClass.iff_of_isIso

Take the short exact sequence for the isomorphism $M\to N$ and its kernel. The kernel is zero and belongs to the closed class. Applying the closed-class property to this sequence gives $P(M)\leftrightarrow P(N)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=156#L155)

### L158 H.subsingleton_of_id_eq_zero

An Ext class equals its composition on the source side with the degree-zero identity. Since $\mathrm{id}_N=0$, that composition is zero, so every class is zero. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=159#L158)

### L163 StepwiseFourLemma

For each short exact sequence and threshold $r$, require the quotient term to satisfy the first $r$ conditions whenever the middle term satisfies the first $r$ and the kernel satisfies the first $r-1$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=165#L163)

### L170 Devissage

In addition to the stepwise condition in StepwiseFourLemma, require the objects for which the comparisons are bijective in every degree to form an IsClosedClass. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=171#L170)

### L176 Comparison.devissage

Map a short exact sequence by the two exact functors. The natural transformation $\eta$ and Comparison.pull_hom_contravariant give a morphism of the contravariant long exact sequences. The four_lemma gives the stepwise property, and five_lemma gives the short exact sequence property of the closed class. If the original identity arrow is zero, preservation of zero arrows makes both mapped identities zero. By H.subsingleton_of_id_eq_zero both Ext groups have only the zero element, so the comparison is bijective. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=181#L176)

### L185 Type class instance

The degree-zero Čech fiber power has one entry per tuple, so the common-image condition is automatic. Taking the sole entry is inverse to forming its singleton tuple. The pointwise bijections give an isomorphism. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=186#L185)

### L191 cech_descent_step

Let $R$ pair each point $y$ of the image with every $x$ satisfying $p(x)=y$. Points with $m+1$ witnesses are the degree-$m$ Čech points. Forgetting $y$ gives the tuple, and the image of its first entry recovers $y$. Let $C_i$ be the free abelian functor on points with $i$ witnesses and put $Q_i=C_i/\partial C_{i+1}$. By shortExact_cokerBoundary, each $i$ gives $0\to Q_{i+1}\to C_i\to Q_i\to0$.

Induct on the number $k$ of conditions. If all Čech levels satisfy the first $k$, every $Q_i$ for $i\ge2$ does too. The assertion is vacuous for $k=0$. At the successor step the induction hypothesis gives one fewer than $k$ conditions on $Q_{i+1}$. The middle term $C_i$ is isomorphic to the free abelian functor of the matching Čech level. Transport this short exact sequence along the isomorphism and apply StepwiseFourLemma to give the first $k$ conditions on $Q_i$.

Every point in the image has a witness, so each generator at the zero-witness level is a boundary and $Q_0=0$. Thus $Q_1\to C_0$ is an isomorphism, with $C_0$ the free abelian functor on the image. Also $C_1$ comes from the one-factor Čech level, namely $E$. Transport $0\to Q_2\to C_1\to Q_1\to0$ by these isomorphisms. The first $r$ conditions for $E$ and first $r-1$ for $Q_2$ give the result by one more application of the stepwise lemma. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=205#L191)

### L210 Devissage.bijective_range_of_cech

The degree-zero Čech level is isomorphic to $E$. By IsClosedClass.iff_of_isIso, all degrees are bijective on the free abelian functor of $E$. For each $r$, apply cech_descent_step using threshold $r$ on $E$ and $r-1$ on every Čech level. By forall_bijective_iff_bijectiveUpTo, the comparisons on the image are bijective in all degrees. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=212#L210)

### L216 IsCover

Take the inclusion of the image subfunctor into $Y$ and apply the free abelian group functor. Require its cohomology pullback for coefficients $F$ to be bijective in every degree. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source#L216)

### L218 IsPointwiseSurjective.isCover

If $p$ is pointwise surjective, its image is all of $Y$, so the image inclusion is an isomorphism. Apply IsCohomEquiv.of_isIso. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=220#L218)
