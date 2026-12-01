# Degree-zero column classes and quantitative conditions on the filling data

Let $K_f$ stabilize the standard lattice of $X_0$, and let $K_N$ be the preimage of the subgroup that also preserves the graded lattice of $Y_0$. The column level $K_{\rm col}$ imposes additional congruences at chosen places over two auxiliary primes. Compute the indices of these two inclusions in turn. [Lattice stabilizer index and column class count](#l16-datarelindex_latstabilizer "Starts at the first subsection for these definitions or lemmas")

The reduction image of the Bessel subgroup also has a unipotent part whose order follows from the local principal level measure. [Order of the Bessel subgroup's reduction image](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l275-card_reducedimage_bessels)

The mass ratio needed for the real-place estimates comes from a class sum over norm-one vectors, with error controlled by finite Gauss sums. [Mass ratio for adjacent ranks](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean#l21-abs_log_mass_ratio_sub_le)

## Index from the finite groups at split places

### L16 Data.relIndex_latStabilizer

Compatibility with the lattice basis says that the specified last row agrees modulo $\pi$ with the last row of the identity. The order of $\pi$ at each $w\mid\pi$ is exactly $1$, so test this in each residue field. Acting by inverse transpose on column vectors, the condition is equivalent to fixing the specified nonzero standard vector. Hence $K_N$ is the preimage under reduction of $K_f$ at the places $w\mid\pi$ of the corresponding local stabilizers. [Lean source · Last-row congruence as a local vector stabilizer under inverse transpose](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=28#L23)

These split places are disjoint from their conjugates, and reduction onto the product of the groups $\mathrm{GL}_k(\mathbb F_N)$ is surjective. The group $\mathrm{GL}_k(\mathbb F_N)$ acts transitively on nonzero vectors, so the stabilizer of one has index $N^k-1$. Multiply the indices at all places and use $|\mathcal P_N|=f$ to obtain $[K_f:K_N]=(N^k-1)^f$. [Number of places in the split level](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l35-datacard_piplaces) · [Index of a vector stabilizer in the general linear group](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l103-index_stabilizer_gl_vector) · [Lean source · Surjective reduction and product of the indices](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=22#L13)

[Lean source](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=28#L16)

### L30 Data.card_classes_filling

All rational stabilizers at the column level are trivial, so the number of column double cosets equals the class sum weighted by the reciprocals of the stabilizer orders. The weighted class sum at the standard lattice stabilizer is $\operatorname{mass}(E,k)$. Passing to $K_{\rm col}$ multiplies it by $[K_f:K_{\rm col}]$. [Trivial stabilizers at the degree-zero column level](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l66-dataclassaut_columnlevel_eq_bot) · [The class sum scales by the relative index](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l142-classsum_one_of_le) · [Lean source · Expressing the class count as a weighted class sum](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=34#L30)

Factor the index along $K_{\rm col}\subseteq K_N\subseteq K_f$. Since $K_{\rm col}$ is the kernel of reduction of $K_N$ at the chosen places, the first index is the order of the reduction image of $K_N$. The degree-zero embedding identifies this image with $\mathrm{reducedImage}(\mathrm{besselH})$ for the degree-zero Bessel part of $Y_0$. The second index is $(N^k-1)^f$. Multiplication gives

$$
|\mathrm{Classes}|
=|\mathrm{reducedImage}(\mathrm{besselH})|\,(N^k-1)^f\,\operatorname{mass}(E,k).
$$

[Lean source · Factoring the relative index and using the order of the reduction image](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=37#L32)

[Lean source](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=37#L30)

## Conditions for real-place filling

### L40 The filling data satisfy IsAdmissible

To check admissibility of the filling data, put $o=\varrho$, $n=o+1$, $m=2n$, and $h=m-1$, so $r=k+h$. Write $X=\log x$, $B=\log b$, $G=\log g$, and $Z=\log N$, and set [Admissibility conditions for the filling data](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l301-fillingisadmissible)

$$
d_E=\operatorname{rd}_E,\qquad R=\log d_E,\qquad
W=\sum_v\log w(v),\qquad H=\log\frac{g d_E}{2\pi},\qquad
H_0=\log\frac{\sqrt{d_E}}{2\pi}.
$$

Here $w(v)$ is the nominal weight. The scale bounds give $X\ge100$, $10^{12}X\le B\le e^{X/100}$, $x^{1/2}\le m\le2x^{1/2}$, $k\ge x^5/e^2$, $r\le2k$, $f\le x^{12}$, $19B\le G\le22B$, $10X\le R\le12X$, and $0\le W\le2fB$. The choice of level prime gives

$$
Z=m W/f+hH-\tfrac{15}{2}B+\xi,\quad 0\le\xi\le\sqrt B,\qquad
mB\le Z\le30mB .
$$

[Rank and scale bounds](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l143-k-的界) · [Nominal weights](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l18-名义权的指数界) · [Window for the level prime](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l157-datalog_n_mem_window)

**Level maps and basic size bounds.** The column level is the preimage of the principal congruence subgroup under the embedding. The change of finite frame identifies the reduction map for the filling data with reduction in the standard finite unitary group. Lift a residue-group element under standard reduction and transport the lift through the frame change to get its preimage. At the archimedean places, $x^{10}\le|\varpi_v|\le x^{12}\le b$ and $|\kappa_v|=g|\varpi_v|/(2\pi)$, giving $1\le|\kappa_v|\le b^{23}$. The bound $Z\le30mB=60nB$ gives $N\le b^{60n}$. For $\tau=b^{fk/4}$ the codimension factor is $2b^{3fk/2}/g^{fk}\le1$. If $C_B$ is the number of Bessel coordinates, then $1\le C_B((k-1)!)^f\le b^{5fk/4}$, so in particular $C_B\le b^{2fk}$. [Description of the column level as a preimage](/proof/notes?file=src%2FNew%2FFilling%2FFillingData.lean#l144-datacolumnlevel_zero_eq_comap) · [Frame change and lifting residue-group elements](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l82-reduction_finiteequiv_iff) · [Lifting formula for reduction](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l196-reducefamily_liftresidue) · [Factorial bound for the Bessel coordinate count](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l42-datacard_besselcoord_mul_factorial_le)

**Errors from the relative index and the mass ratio.** Put $M_j=\operatorname{mass}(E,j)$, $F=\sum_{i=k}^{r-1}\log(i!)$, and $T=\sum_{i=k+1}^r i=h(k+o+1)$. Write

$$
\eta=kZ-\log(N^k-1)
=\log\!\left(1+\frac{1}{N^k-1}\right),\qquad
\log\frac{M_r}{M_k}
=f\bigl((T-h/2)R+F-T\log(2\pi)\bigr)+\varepsilon.
$$

Since $N^k\ge N\ge2$, we have $0\le\eta\le2/N\le B$. Thus the relative index $(N^k-1)^f$ is at least $(N^k/b)^f$. The second formula follows by summing the mass-ratio estimate for adjacent ranks from $k$ to $r-1$. With parameter $o$, that estimate assumes $8f\le2^o$ and $4o+12\le k$ and gives $|\varepsilon|\le2h/2^o$. The condition $100m\le k$ gives the second assumption. For the first and the error bound, use $o\ge x^{1/2}/3$ to obtain

$$
o\log2\ge x^{1/2}/6\ge10B\ge9B+\log(8m),\qquad
Z\ge mB\ge9B+\log(8f).
$$

Since $9B\ge12X\ge\log f$, these estimates give $8f\le2^o$. They also give $2h/2^o\le b^{-9}/4$ and $2f/N\le b^{-9}/4$. With $\Lambda=\log(1+b^{-9})$, it follows that

$$
|\varepsilon|+f\eta\le b^{-9}/2\le\Lambda .
$$

[Mass-ratio estimate for adjacent ranks](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean#l21-abs_log_mass_ratio_sub_le) · [Lean source · Summing the estimates and controlling both errors](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=57#L47)

**Formal degree and the energy ratio.** Write $D_{\rm B}$ for the total formal degree. The Weyl estimate defines a remainder $S$ by

$$
\log D_{\rm B}+f\bigl(F+\log((k-1)!)\bigr)=m(k-1)W+S,
\qquad 0\le S\le S_{\max}=m(mW+fr/x).
$$

Write $R_H=|\mathrm{reducedImage}(\mathrm{besselH})|$ and $U_g=g^{fo(2k+h)}$. The Bessel subgroup has $R_H U_g$ elements in its reduction image, and the column class count is $C=R_H(N^k-1)^f M_k$. Thus the column dimension is $C C_B$, and the ratio of the two energies is

$$
\frac{E_{\rm main}}{E_{\rm Bessel}}
=\frac{(C C_B)^2/(D_{\rm B}M_r)}{R_H U_g C C_B}
=\frac{(N^k-1)^f C_B M_k}{U_g D_{\rm B}M_r}.
$$

Put $J=f h(oH+H_0)-mW$ and $A_B=\log C_B+f\log((k-1)!)$. Substitute the formulas for the mass ratio, formal degree, and $Z$. The factorial sum $F$ cancels, giving

$$
\log(E_{\rm main}/E_{\rm Bessel})
=fk(G-\tfrac{15}{2}B)+A_B
  +fk\xi-S-J-(\varepsilon+f\eta).
$$

Here $A_B\in[0,5fkB/4]$. To bound the last four terms, use $0<H\le23B$, $|H_0|\le2B$, and $W\le2fB$ to obtain $|J|+S_{\max}\le20fm^2B+fmr/x$. Dividing by $fkB$ bounds the two summands by $80e^2/x^4$ and $4/(\sqrt{x}B)$, respectively. Each of these and $B^{-1/2}$ is at most $1/64$. Also $\log2+\Lambda\le2\le fkB/64$. Hence

$$
|J|+S_{\max}+\log2+\Lambda+fk\sqrt B\le fkB/4 .
$$

Substitute this bound into the energy ratio. Since $G\ge19B$, the lower bound is at least $(19-31/4)fkB+\log2\ge44\log\tau$. The upper bound is $fk(G-6B)-\log2$, which equals $-\log(\tau^{18}\cdot 2b^{3fk/2}/g^{fk})$. Exponentiating gives $\tau^{44}E_{\rm Bessel}\le E_{\rm main}$ and $\tau^{18}\operatorname{codimFactor} E_{\rm main}\le E_{\rm Bessel}$. [Upper and lower estimates for the total formal degree](/proof/notes?file=src%2FNew%2FFilling%2FDegreeBounds.lean#l61-datalog_filling_besseldegree_mem_icc) · [Order of the Bessel subgroup's reduction image](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l275-card_reducedimage_bessels) · [Definitions of the energies](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l268-fillingcolumndim "Starts at the first subsection for these definitions or lemmas") · [Lean source · Logarithmic remainder and the two comparisons](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=81#L58)

**Bandwidth bound.** The archimedean product formula gives $\sum_v\log|\kappa_v|=fH$. Since $n^7\le x^{7/2}\le k$, the natural-number difference $k-n^7$ agrees with the real difference. Put $D_0=hH-G-Z=\tfrac{15}{2}B-G-mW/f-\xi$. The logarithm of the bandwidth product multiplied by $D_{\rm B}$ is

$$
f\log\frac{\operatorname{vol} U(k)}{\operatorname{vol} U(r)}
+fhk\log\pi+7fkB+f(k-n^7)D_0+\log D_{\rm B}.
$$

The logarithm of the compact unitary group volume ratio is $-h\log2-T\log\pi+F$. Substituting this and the formal-degree formula turns the expression into

$$
A_*+J+S+fk(\tfrac{29}{2}B-G-\xi)-f\log((k-1)!),
\qquad
A_*=fh\bigl(o\log(2/(d_E g))-\log\sqrt{d_E}\bigr)-f n^7D_0 .
$$

The first term in $A_*$ is nonpositive, and $-D_0\le(23+2m)B$. By $n\le x^{1/2}$, $m\le2x^{1/2}$, and $k\ge x^5/e^2$, we have $n^7(23+2m)\le23x^{7/2}+4x^4\le k$, so $A_*\le fkB$. Using $J+S\le fkB/4$ and $G\ge19B$, the logarithm is at most $(1+1/4+29/2-19)fkB\le0$. Thus the bandwidth product is at most $D_{\rm B}^{-1}$. [Archimedean product of the generator of the different](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l358-parametersprod_varpi_eq_rootdiscr_pow) · [Bandwidth constant and compact group volumes](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l18-shapeopencellconst "Starts at the first subsection for these definitions or lemmas") · [Lean source · Scale inequality for $A_*$](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=63#L62)

**Open-cell constant and covolume.** Write $V_{\mathcal O}=\operatorname{vol}(\widehat{\mathcal O}_E)=(d_E/2)^{-f}$ and $d=o(k+o)$. Let $F_{\rm fr}$ be the frame-scale product and $\nu$ the unipotent covolume. Their definitions give

$$
\nu F_{\rm fr}
=\frac{U_g}{N^{fk}}V_{\mathcal O}^{-d}\,d_E^{fo/2},\qquad
c_*=\left(\frac{\pi^k}{(k-1)!\,N^k}\right)^f d_E^{f/2}V_{\mathcal O}^{k}.
$$

The open-cell constant is $c_G=(\operatorname{vol} U(k)/\operatorname{vol} U(r))\,2\pi^k/(k-1)!$. The quantity $\mathrm{packetConst}$ to be bounded is $R_H U_g^2 C c_*$. Substitute the formulas for energy and covolume. Omitting the error factor $1+b^{-9}$, the ratio of the proposed upper bound to $\mathrm{packetConst}$ is

$$
\frac{(N^k-1)^f M_k}{M_r}\,
\frac{c_G^f}{c_*}\,
\frac{d_E^{fo}}{N^{2fk} V_{\mathcal O}^{2d+n}} .
$$

Here use the column count $C/R_H=(N^k-1)^f M_k$. The factor $C_B^2$ cancels $C_B^{-2}$ from the frame factor. Upon taking logarithms, use $2d+n+k=T-2o$. The factorial sum $F$ from the compact-group volume, the discriminant terms, and the $\log(2\pi)$ terms cancel the main terms of the mass ratio. This leaves $-\varepsilon-f\eta$. Restoring $1+b^{-9}$ gives a logarithm at least $\Lambda-|\varepsilon|-f\eta\ge0$, proving the final condition. The column level, reduction map, and size conditions now establish admissibility of the filling data. [Definitions of the covolume and Siegel constant](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l148-fillingframescalesq "Starts at the first subsection for these definitions or lemmas") · [Volume of the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq) · [Lean source · Expanding the definitions and cancelling common factors](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=81#L64)

[Lean source](/?file=src%2FNew%2FFilling%2FFillingAdmissible.lean&view=source&end=81#L40)
