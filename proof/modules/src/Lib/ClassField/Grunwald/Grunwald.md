# 素数指数的 Grunwald 定理与特征的对称化

### L19 grunwald

将给定有限处集 $S$ 扩到有限集 $T$，使主伊代尔与在 $T$ 外为单位的伊代尔生成整个有限伊代尔群。由 $S$ 单位定理，$T$ 单位群为有限生成阿贝尔群，故模 $p$ 次幂只有有限个类。令 $Q$ 为其中代表 $x_q$ 的主伊代尔未被 $\psi$ 杀掉的类。因 $\psi^p=1$，这一条件与代表无关，而且 $x_q$ 无法在 $E^\times$ 中写成 $p$ 次幂。

取 $x_q$ 在 $\Omega$ 中的一个 $p$ 次根 $r_q$，并设 $H$ 为模 $p$ 圆分特征的核。若 $H$ 固定 $r_q$，则 $r_q$ 属于 $\Omega^H$。扩张次数 $d=[\Omega^H:E]$ 整除 $|(\mathbb Z/p\mathbb Z)^\times|=p-1$。取范数给 $N(r_q)^p=x_q^d$，再由 $\gcd(d,p)=1$，用 Bézout 等式可把 $x_q$ 写成 $E^\times$ 中的 $p$ 次幂，矛盾。因此 $H$ 中移动 $r_q$ 的元素形成非空开集。由 `chebotarev`，选 $T$ 外范数为素数的处 $w_q$，并在其上选处及一个属于该开集的 Frobenius。若 $x_q$ 在 $E_{w_q}$ 中是 $p$ 次幂，则 `smul_root_eq_of_local_pow` 说明固定 $\mu_p$ 的该 Frobenius 必固定 $r_q$，又矛盾。

令 $U$ 是在 $T$ 外为单位、且在各 $w_q$ 为局部 $p$ 次幂的有限伊代尔群。局部 $p$ 次幂子群开，而 $Q$ 有限，故 $U$ 开。若主伊代尔 $x\in U$ 而 $\psi(x)\ne1$，则 $x$ 是 $T$ 单位，其类 $q$ 的代表与 $x$ 相差一个 $T$ 单位的 $p$ 次幂，从而代表在 $w_q$ 是局部 $p$ 次幂，违反选取。因此 $\psi|_U$ 在主伊代尔交 $U$ 上平凡。由 $\mathbb Q/\mathbb Z$ 的可除性，用 `exists_monoidHom_extend` 将它延到一个杀掉全部主伊代尔的特征 $\theta$。$\theta$ 的核包含开群 $U\cap\ker\psi$，故连续。$E$ 全虚，由 Artin 存在定理 `exists_comp_artinMap`，$\theta$ 来自连续 Galois 特征 $\chi$。每个在 $T$ 外为单位的伊代尔的 $p$ 次幂属于 $U$，所以 $\theta^p$ 在这些伊代尔上平凡，也在主伊代尔上平凡。它们生成整个有限伊代尔群，故 $\theta^p=1$。由全局 Artin 映射满射，$p\chi=0$。

对题设允许的 $(u,x)$，单处伊代尔在 $T$ 外为单位，因为 $u\in S\subseteq T$ 或 $x$ 本身为局部单位。每个 $w_q$ 在 $T$ 外且范数为素数，故两种情形下都有 $u\ne w_q$。单处伊代尔在每个 $w_q$ 的分量为 $1$，是 $p$ 次幂，因而属于 $U$。在它上面 $\chi\circ\operatorname{Art}=\theta=\psi$。 [可除群上的特征延拓](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l128-exists_monoidhom_extend) [Lean 源码](/?file=src%2FLib%2FClassField%2FGrunwald%2FGrunwald.lean&view=source&end=50#L19)

### L56 QZChar.symmetrise

将 $\chi$ 与沿 $g\mapsto cgc^{-1}$ 拉回的特征相加，得到 $g\mapsto\chi(g)+\chi(cgc^{-1})$。共轭连续且为群同态，故拉回和相加都保留连续特征的性质。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGrunwald%2FGrunwald.lean&view=source#L56)

### L60 QZChar.ideleChar

依次取有限伊代尔的 Artin 像、$\chi$ 在阿贝尔化上的值，再用 $\mathbb Q/\mathbb Z\to\mathbb C^\times$ 的指数映射 $t\mapsto e^{2\pi i t}$。三步都是群同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGrunwald%2FGrunwald.lean&view=source#L60)

### L62 QZChar.abelianLift_symmetrise

取 $g$ 代表 $\operatorname{Art}(a)$。由 `artinMap_star`，$\operatorname{Art}(\bar a)$ 由 $cgc^{-1}$ 代表。故对称化的值为 $\chi(g)+\chi(cgc^{-1})$，改用乘法记号即等式右侧的乘积。 [`artinMap_star`](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FConjugation.lean#l36-artinmap_star) [Lean 源码](/?file=src%2FLib%2FClassField%2FGrunwald%2FGrunwald.lean&view=source&end=64#L62)
