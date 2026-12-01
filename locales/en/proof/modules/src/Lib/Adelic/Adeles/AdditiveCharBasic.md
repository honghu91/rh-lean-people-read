# The conductor at the finite adeles and the self-annihilator of a number field

The standard finite additive character $\psi_f$ is defined using the trace of a representative in the number field. We determine the annihilator of the integral finite adeles, then combine it with the trace pairing at the infinite places. [Construction of the finite and full adelic additive characters](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean)

### L15 isOfFinOrder_ψf

For a finite adele $x$, clear denominators to find a positive integer $N\ne0$ with $Nx$ integral. The integral finite adeles lie in the kernel of $\psi_f$. The additive character law gives $\psi_f(x)^N=\psi_f(Nx)=1$. [Clearing denominators of finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean source · Using a nonzero integral multiple to prove finite order](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=16#L15)

### L18 continuous_ψf

The integral finite adeles form an open neighborhood of zero on which $\psi_f$ is identically one. Thus $\psi_f$ is continuous at zero, and translation by the character law gives continuity everywhere. [Lean source · An open neighborhood of zero in the kernel](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=19#L18)

### L21 continuous_stdAddChar

The full adelic character is the product of $\psi_f$ on the finite part and the circle-valued exponential of a continuous real linear function on the infinite part, so it is continuous. [Lean source · Continuity of both factors](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source#L21)

### L25 forall_ψf_mul_eq_one

Write a finite adele as $x=a+x_0$ with $a\in E$ and $x_0$ integral. For integral $u$ the product $ux_0$ is integral, so $\psi_f(ux)=\psi_f(ua)$. By density of global integers in the integral finite adeles and continuity, this value is one for every integral $u$ exactly when it is one for every $u\in\mathcal O_E$. There the character is the circle exponential of the trace, giving the condition [Representatives modulo the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l138-exists_sub_mem_%C3%B4)

$$
\operatorname{Tr}_{E/\mathbb Q}(a\mathcal O_E)\subseteq\mathbb Z.
$$

This is the trace-dual description of membership of $a$ in the codifferent $\mathfrak d^{-1}$. It is equivalent to $da\in\mathcal O_E$ for every $d\in\mathfrak d$. Since every $dx_0$ is integral, this in turn is equivalent to integrality of every $dx$. [Density of global integers in the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l129-dense_ô) · [Lean source · The trace dual gives the annihilator](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=30#L23)

### L32 eq_zero_of_forall_mul_integral

Assume $xa$ is integral for every finite adele $x$. Every neighborhood of zero contains a set $N\widehat{\mathcal O}_E$ with $N\ne0$. Take $x=N^{-1}$ to obtain $a\in N\widehat{\mathcal O}_E$. Thus $a$ belongs to every neighborhood of zero, so the Hausdorff property gives $a=0$. [Neighborhood basis at zero for finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l95-mem_nhds_zero_finadele_iff) · [Lean source · Testing by the reciprocal of a denominator](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=34#L32)

### L38 eq_of_ψf

If $\psi_f(ta)=\psi_f(tb)$ for all $t$, then $\psi_f(t(a-b))=1$. Fix any $r$ and take $t$ to be $ru$ as $u$ ranges over the integral finite adeles. By L25, $d r(a-b)$ is integral for a fixed nonzero $d\in\mathfrak d$. Since $d$ is invertible in the number field, $dr$ still ranges over all finite adeles. L32 gives $a-b=0$. [Lean source · Using a nonzero element of the different to remove the integrality condition](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=41#L36)

### L43 ψf_star

For a diagonal element of the number field, $\psi_f(a)$ is defined by the trace. Conjugation is a $\mathbb Q$-algebra automorphism and preserves the trace, so $\psi_f(\bar a)=\psi_f(a)$. Continuity and the density of the number field in the finite adeles extend this equality to all finite adeles. [Lean source · Trace invariance on the field and extension by density](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=44#L43)

### L48 abs_norm_eq_prod_norm_sq

The complex embeddings of a totally imaginary number field occur in conjugate pairs. Each pair contributes $|\Phi_v(x)|^2$ to the absolute norm product, so $|N_{E/\mathbb Q}(x)|=\prod_{v\mid\infty}|\Phi_v(x)|^2$. [Lean source · Grouping the field norm by pairs of embeddings](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=49#L48)

### L51 one_le_prod_norm_Φ

A nonzero algebraic integer has nonzero integer field norm and hence absolute norm at least one. Substitute the formula in L48 and take square roots to get $\prod_v|\Phi_v(y)|\ge1$. [Lean source · Bounding the absolute value of a nonzero integer norm](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=54#L51)

### L56 trace_eq_sum_Φ

The trace is the sum of the values at all complex embeddings. Each infinite place contributes a conjugate pair whose sum is $2\Re\Phi_v(x)$. Thus $\operatorname{Tr}_{E/\mathbb Q}(x)=\sum_{v\mid\infty}2\Re\Phi_v(x)$. [Lean source · Summing real parts over conjugate pairs](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=58#L56)

### L62 psi_toAdele

On the diagonal of the number field the finite exponential has parameter $\operatorname{Tr}(a)$, and by L56 the infinite parameter is its negative. They cancel and the standard adelic character is identically one there. [Lean source · Cancellation of finite and infinite factors on the diagonal](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=62#L60)

### L64 exists_eq_emb_of_trace_rat

Suppose $z=(z_v)_v$ satisfies $\sum_v2\Re(\Phi_v(b)z_v)\in\mathbb Q$ for each $b\in E$. Choose a rational basis $e_i$ of $E$. The real Minkowski isomorphism makes $\Phi(e_i)$ a real basis at infinity, so write $z=\sum_i c_i\Phi(e_i)$. Take the trace-dual basis $e_j^\vee$ to $e_i$. With $b=e_j^\vee$, L56 identifies the pairing sum with

$$
\sum_i c_i\operatorname{Tr}(e_j^\vee e_i)=c_j.
$$

Every $c_j$ is therefore rational. Thus $a=\sum_i c_i e_i$ belongs to the number field and $z=\Phi(a)$. [Complex-place Minkowski isomorphism](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l82-exists_mixedequiv) · [Lean source · Rational coefficients from the trace-dual basis](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=70#L64)

### L74 mem_ratAdeles_of_psi

Assume $x=(z,x_f)$ satisfies $\psi(bx)=1$ for every $b\in E$. The finite character $\psi_f(bx_f)$ is the exponential of a rational trace, so write it as $\exp(2\pi i q_b)$ with $q_b\in\mathbb Q$. The hypothesis gives

$$
\exp\!\left(2\pi i\left(q_b-\sum_v2\Re(\Phi_v(b)z_v)\right)\right)=1.
$$

The quantity in parentheses is an integer. Hence the real pairing sum is rational for every $b$. By L64 there is an $a\in E$ with $z=\Phi(a)$. Cancellation with the same infinite contribution for the diagonal element $a$ yields $\psi_f(bx_f)=\psi_f(ba)$ for every $b\in E$. Continuity and density extend this identity to all finite adelic multipliers. L38 identifies $x_f=a$ in the finite adeles, so $x$ is the diagonal image of a field element. [Lean source · Using the rational phase, density, and nondegeneracy](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=77#L72)

### L79 eq_zero_of_forall_stdAddChar_eq_one

Suppose $\psi(ux)=1$ for every full adele $u$. Taking diagonal multipliers, L74 puts $x$ in the diagonal image of the field. Taking multipliers supported on the finite part gives $\psi_f(t x_f)=1$ for every $t$, so $x_f=0$ by L38. The field embeds injectively into each finite completion, so the diagonal element is zero. [Lean source · Identifying the diagonal point and using finite nondegeneracy](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean&view=source&end=81#L79)
