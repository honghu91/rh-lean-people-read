# Self-dual lattices and Heisenberg characters of the finite adeles

On the finite adeles of a CM field, adjust the standard character by the skew factor from the Weil data so the integral finite adeles are their own annihilator. This character then gives the finite semicharacter, the vacuum function, and the Heisenberg bicharacter. [Annihilator of the standard finite character from the different ideal](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l25-forall_ψf_mul_eq_one)

### L17 stdLattice

The standard lattice is $\widehat{\mathcal O}_E^\iota$, consisting of finite adelic vectors whose coordinates are all integral. These vectors form an additive subgroup. [Lean source · The integral-vector submodule as an additive lattice](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=18#L16)

### L22 psi₀

Put $\lambda=\jmath\alpha\bar\alpha$, where $\jmath$ and $\alpha$ are from the Weil data. Define $\psi_0(z)=\psi_f(\lambda z)$ with the circle values regarded as complex numbers. Multiplication by the fixed $\lambda$ preserves addition, giving a complex-valued additive character. [Lean source · Adjusting the finite character by the Weil factor](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=22#L20)

### L27 traceOneAdele

Embed the integral element $c_0$ from the Weil data diagonally in the finite adeles and continue to write it as $c_0$. [Lean source · Embedding the specified trace-one element](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=27#L26)

### L30 half

Embed the field element $1/2$ diagonally into the finite adeles to get the constant used in the character argument. [Lean source · The rational scalar $1/2$ as a finite adele](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=30#L29)

### L32 psi₀_apply

The definition of the adjusted character gives $\psi_0(z)=\psi_f(\jmath\alpha\bar\alpha z)$. [Lean source · Unfolding the multiplicatively shifted character](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L32)

### L34 norm_psi₀

The values of $\psi_f$ belong to the unit circle. As complex numbers they still have modulus one, so $|\psi_0(z)|=1$. [Lean source · Modulus one from the circle-valued character](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L34)

### L36 continuous_psi₀

Multiplication by the fixed $\lambda$, the character $\psi_f$, and inclusion of the circle into the complex numbers are continuous. Their composition gives continuity of $\psi_0$. [Lean source · Continuity under composition](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=37#L36)

### L39 psi₀_star

Since $\bar\jmath=-\jmath$, we have $\bar\lambda=-\lambda$. The standard finite character is invariant under conjugation, so

$$
\psi_0(\bar z)=\psi_f(\lambda\bar z)=\psi_f(\bar\lambda z)=\psi_0(-z).
$$

[Lean source · The skew factor and conjugation of the standard character](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L39)

### L43 forall_psi₀_mul_eq_one_iff

Let $\mathfrak d$ be the different ideal. The annihilator criterion for the standard finite character says that $\psi_0(zu)=1$ for every integral $u$ exactly when $d\lambda z$ is integral for every $d\in\mathfrak d$. At each place $w$, a local generator of $\mathfrak d$ has multiplicative valuation $\exp(-e_w)$, where $e_w$ is the exponent of the place in the different. The Weil data require $v_w(\lambda_w)=\exp(e_w)$. Their product is a local unit, so the integrality condition is exactly $z_w\in\mathcal O_w$ for every $w$. Thus $\widehat{\mathcal O}_E$ is self-dual for $\psi_0$. [Local valuations required of the Weil data](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l30-weildata) · [Lean source · Self-duality using local generators of the different](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=47#L41)

### L49 traceOneAdele_mem

The element $c_0$ is a global algebraic integer, so its diagonal image is integral at every finite place. [Lean source · Integrality of the finite adele from global integrality](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source#L49)

### L52 traceOneAdele_add_star

In the number field $c_0=(1-\jmath^{-1})/2$ and $\bar\jmath=-\jmath$, so $c_0+\bar c_0=1$. The diagonal embedding preserves addition and conjugation, so the identity holds in the finite adeles as well. [Lean source · Adding the trace-one element to its conjugate](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=53#L51)

### L56 two_mul_half

The identity $2\cdot(1/2)=1$ holds in the field and is preserved by the ring homomorphism to the finite adeles. [Lean source · Transporting the rational scalar identity](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=56#L55)

### L59 star_half

Conjugation fixes rational numbers and therefore fixes $1/2$ in the finite adeles. [Lean source · Conjugation fixes rational scalars](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=59#L58)

### L63 psi₀_eq_one_of_mem

If $z$ is integral, self-duality gives $\psi_0(zu)=1$ for every integral $u$. Taking $u=1$ gives $\psi_0(z)=1$. [Lean source · Testing self-duality at the integral identity](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=64#L63)

### L66 psi₀_congr

If $a=b+(t+\bar t)+o$ with integral $o$, then $\psi_0(o)=1$. Also $\psi_0(\bar t)=\psi_0(-t)=\psi_0(t)^{-1}$, so $\psi_0(t+\bar t)=1$. Applying additivity of the character to $\psi_0(a)$ gives $\psi_0(a)=\psi_0(b)$. [Lean source · The character kills an integral term and a conjugate pair](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=67#L66)

### L70 semichar

For an adelic vector $x$, define $\operatorname{sc}(x)=\psi_0(c_0(x^*x)/2)$, where $x^*x=\sum_i\bar x_i x_i$ and $c_0$ is the trace-one element. [Lean source · Quadratic expression for the finite semicharacter](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=70#L69)

### L74 finVac

The finite vacuum takes value $\operatorname{sc}(x)$ on the standard integral lattice and is zero off it. This restricts the semicharacter to integral vectors. [Lean source · Supporting the finite vacuum on the standard lattice](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=74#L72)

### L80 finHeis

Define $\beta(x,y)=\psi_0(\tfrac12 y^*x)$. The argument is additive in each variable, so $\beta$ is multiplicative in each variable, continuous, and of modulus one. To check $\beta(x,x)=1$, put $t=c_0(x^*x)/2$. The form $x^*x$ is self-conjugate and $c_0+\bar c_0=1$, so $t+\bar t=(x^*x)/2$. L66 gives $\psi_0$ value one on that sum. This proves all the bicharacter conditions for the Heisenberg datum. [Lean source · Alternation from the trace-one and self-conjugacy identities](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean&view=source&end=82#L78)
