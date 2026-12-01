# Constructing the open-cell section from the frame Gram matrix

Use the frame $F$ and complementary frame $F'$, with projection $P_o$ onto the last coordinate, and put $B_o=I-P_o$. On the space spanned by these columns the real-place Hermitian form has matrix

$$
J_C=
\begin{pmatrix}-P_o&B_o\\B_o&P_o\end{pmatrix}.
$$

The vectors $e_a$ and $e_a^*$ form pairs. The last pair consists of the negative vector $z$ and the positive vector $x_{k_0}$. [Matrix formula for the section on the two frames](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l48-sectionmatrix) · [The frame form in the section construction](#l25-gramsection)

### L17 sectionMatrix_mul_frameCols

Multiply the explicit matrix of the section on the right by $F$. Since $F^*F=I$ and $(F')^*F=0$, the orthogonal-complement term and the complementary-frame term vanish, leaving $S=\mathrm{sectionFrame}(Z)$. [Lean source · Using orthogonality to read off the first group of columns](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=18#L17)

### L20 frameCols_gram_sectionMatrix

Write $Y=Y(Z,Z^*)$ and $D=D(\sqrt{\delta(Z)})$. The value of the section on $F$ is $(FY+F'D)Z$. Multiplication on the left by $F^*J_1$ gives $(-P_oY+B_oD)Z$. Since $P_oY=-P_o$ and $B_oD=B_o$, the factor in parentheses is $I$, so the frame pairing matrix is $Z$. This calculation applies to the explicit matrix formula itself. [Lean source · Computing the section's pairing with the original frame](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=21#L20)

### L25 gramSection

Use the identity outside the open cell. On the open cell we must check that the explicit matrix is unitary for the given form. Put $A=Z^{-1}$, $\xi=A_{oo}$, $s=\sqrt{1-|\xi|^2}$, $D=D(s)$, and $\Delta=D(s^{-1})$. Let $Y=Y(Z,Z^*)$ and $Y'=Y(Z^*,Z)$. In the orthonormal coordinates given by $(F\mid F')$, write

$$
X=\begin{pmatrix}A&Y'\Delta\\0&I\end{pmatrix},
\qquad
V=\begin{pmatrix}Y&A^*\Delta\\D&0\end{pmatrix}.
$$

The matrix $X$ is invertible since its diagonal blocks are invertible. Direct multiplication shows that the first group of columns of $VX^{-1}$ is $(Y,D)^{\mathsf T}Z$ and the second is the section formula on $F'$. Thus on this subspace the explicit section is $VX^{-1}$, and on the orthogonal complement it is the identity. [Lean source · Factoring the explicit section as a quotient of two block matrices](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=40#L25)

To verify unitarity, set $C=A^*P_o A$ and $C'=AP_o A^*$. The coefficient formula gives $Y=-P_o-\frac12 B_o C(I+P_o)$ and $Y'=-P_o-\frac12 B_o C'(I+P_o)$. Also $P_o C P_o=P_o C'P_o=|\xi|^2 P_o$. The two Gram matrices have the following common value.

$$
V^*J_CV=X^*J_C X=
\begin{pmatrix}
-C&A^*\Delta\\
\Delta A&-\Delta C'\Delta
\end{pmatrix}.
$$

The top-left block for $V$ is $-P_o-(C-P_o C P_o)+s^2P_o=-C$. The cross blocks use $-P_oY=-P_oY'=P_o$ and $D B_o=B_o$ to give $A^*\Delta$ in the top right and its adjoint in the bottom left. The bottom-right block for $X$ is $-\Delta C'\Delta+(1-s^{-2}+s^{-2}|\xi|^2)P_o=-\Delta C'\Delta$. These equalities use $s^2=1-|\xi|^2$. Hence $VX^{-1}$ preserves $J_C$. The complement is form-orthogonal to the two frames and the identity preserves its form, so the whole section represents a unitary element. [Lean source · Expanding the Gram blocks and verifying unitarity](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=40#L28)

### L42 measurable_gramSection

The open cell is measurable because it is open. Inside it the matrix formula is real-differentiable and therefore continuous. Outside it the section is constant with value $I$. Gluing across these two measurable sets gives a measurable matrix-valued function, hence a measurable section into the unitary group with its induced measurable structure. [Real differentiability of the section matrix](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l89-differentiableat_sectionmatrix) · [Lean source · Gluing the two measurable pieces](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=45#L42)

### L49 diagLast_sqrt_mul_inv

On the open cell $s=\sqrt{\delta(Z)}>0$. Therefore every diagonal entry of $D(s)D(s^{-1})$ is one, giving the identity matrix. [Lean source · Using positivity to cancel the scale of the last coordinate](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=50#L49)

### L55 coe_gramSection

For $Z$ in the open cell the piecewise definition selects the explicit matrix, so the underlying matrix of $\gamma_Z$ is $\mathrm{sectionMatrix}(Z)$. [Lean source · Evaluating the open-cell branch](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source#L55)

### L57 gramSection_eventuallyEq

If $Z$ lies in the open cell, choose a neighborhood contained in that cell. At every point of the neighborhood, $\gamma_{Z'}$ is defined by the explicit matrix formula, so the two matrix-valued maps agree near $Z$. [Lean source · Applying the formula throughout an open-cell neighborhood](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=58#L57)

### L61 realFrameGram_gramSection

The preceding formula gives the explicit matrix of $\gamma_Z$ inside the cell. Its block $F^*J_1\gamma_ZF$ was computed to equal $Z$, so the section recovers the original Gram matrix. [Lean source · Substituting the section matrix in the frame Gram formula](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=62#L60)

### L66 exists_eq_mul_gramSection_mul

Suppose $Z(\gamma)=Z$ with $Z\in\Omega$. The two sets of columns $(F,\gamma F)$ and $(F,\gamma_Z F)$ have the same Gram matrix.

$$
\begin{pmatrix}-P_o&Z\\Z^*&-P_o\end{pmatrix}.
$$

If $(u,v)$ lies in its kernel, then $v=Z^{-1}P_o u$ and $u=(Z^*)^{-1}P_o v$. The last coordinates satisfy $v_o=\xi u_o$ and $u_o=\bar\xi v_o$. Since $|\xi|<1$, both last coordinates vanish and then $u=v=0$. In particular both sets of columns are linearly independent. By Witt's extension theorem for Hermitian forms, there is a unitary element $g$ taking the first set of columns to the second. [Witt's extension theorem for Hermitian forms](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l140-witt) · [Lean source · Independence from the open-cell condition and application of Witt's theorem](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=76#L64)

Thus $gF=F$ and $g\gamma F=\gamma_Z F$, so $g$ and $g'=\gamma_Z^{-1}g\gamma$ both fix $F$. The frame stabilizer decomposition puts both in $\mathcal U^0\mathcal H$. Take $a=g^{-1}$ and $b=(g')^{-1}$, giving $\gamma=a\gamma_Z b^{-1}$. Both factors can be written as a frame-fixing unipotent element followed by an element of the positive definite unitary group. [Decomposition of the frame stabilizer](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l223-exists_embedh_eq_of_fix_framecols) · [Lean source · Decomposing the two frame stabilizers and rearranging the equality](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=80#L77)

[Lean source](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=80#L66)
