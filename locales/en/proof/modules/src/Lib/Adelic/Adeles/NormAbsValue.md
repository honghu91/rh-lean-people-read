# Norms of finite ideles and local valuations

Let $L/K$ be an extension of number fields. Write $|y|_{F,f}$ for the modulus of a finite idele $y$ of $F$, the product of its normalized local absolute values. Write $N_{L/K,f}$ for the map on ideles induced by the finite adelic norm. [Modulus of a finite idele](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l34-finideleabs "Starts at the first subsection for these definitions or lemmas")

### L16 finIdeleAbs_adeleNorm

Let $h$ be the class number of $L$. By finiteness of the class group and the map from ideles to ideal classes, every finite idele $y$ satisfies $y^h=\mathrm{pr}_L(a)u$, where $a\in L^\times$ and $u$ is a unit at every finite place. Thus $|u|_{L,f}=1$. The adelic norm sends ideles that are local units everywhere to ideles that are local units everywhere. It sends $\mathrm{pr}_L(a)$ to $\mathrm{pr}_K(N_{L/K}a)$. Using the finite part of the product formula on principal ideles and transitivity of norms gives

$$
|N_{L/K,f}y|_{K,f}^{\,h}
=\big|N_{K/\mathbb Q}(N_{L/K}a)\big|^{-1}
=\big|N_{L/\mathbb Q}a\big|^{-1}
=|y|_{L,f}^{\,h}.
$$

Both moduli are positive real numbers and $h>0$, so taking $h$-th roots gives the claim. [Decomposition after taking the class-number power](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l53-pow_classnumber_mem_principal_sup) · [Local units under the adelic norm](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l157-v_adelenorm_eq_one) · [The finite part of the product formula for principal ideles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l38-finideleabs_principalidele)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FNormAbsValue.lean&view=source&end=21#L16)

### L23 norm_localNorm

Let $w$ be a finite place of $L$ and $v$ the finite place of $K$ below it. For $z\in L_w^\times$, write $j_w(z)$ for the idele with component $z$ at $w$ and $1$ elsewhere. The local norm $N_wz$ is defined to be the component of $N_{L/K,f}j_w(z)$ at $v$. By compatibility, $N_{L/K,f}j_w(z)=j_v(N_wz)$. Apply the preceding result to these two ideles and evaluate their moduli at the only places where they can differ from $1$. This gives $\lVert N_wz\rVert_v=\lVert z\rVert_w$. [The adelic norm preserves integral finite adeles (`adeleNorm_mem_Ohat`)](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l145-adelenorm_mem_ohat) · [Norm of a single-place idele (`adeleNorm_locIdele`)](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l151-adelenorm_locidele) · [Definition of the local norm (`localNorm`)](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l142-localnorm) · [Modulus of a single-place idele](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l42-finideleabs_locidele) · [The norm preserves the modulus of finite ideles](#l16-finideleabs_adelenorm)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FNormAbsValue.lean&view=source&end=24#L23)

### L26 v_localNorm

Assume $q_w=q_v^f$. For a nonzero local element $a$, let $\operatorname{ord}_w(a)$ be the additive valuation giving value $1$ to a uniformizer. Then $\|a\|_w=q_w^{-\operatorname{ord}_w(a)}$. The preceding lemma gives

$$
q_v^{-\operatorname{ord}_v(N_wz)}
= q_w^{-\operatorname{ord}_w(z)}
= q_v^{-f\operatorname{ord}_w(z)}.
$$

Since $q_v>1$, we obtain $\operatorname{ord}_v(N_wz)=f\operatorname{ord}_w(z)$. In multiplicative notation in the common value group this says $v_v(N_wz)=v_w(z)^f$. [Local absolute values in terms of valuations](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l20-norm_locfield_eq_q_zpow) · [The local norm preserves the absolute value](#l23-norm_localnorm)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FNormAbsValue.lean&view=source&end=28#L26)
