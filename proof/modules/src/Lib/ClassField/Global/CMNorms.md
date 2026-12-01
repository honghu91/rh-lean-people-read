# CM 范数、实符号与分裂特征标

设 $L$ 是 CM 域，$K=L^+$ 是其最大实子域。以下用 $\bar x$ 表示 $L/K$ 的共轭。

## 有限 adèle 的范数和无穷位

### L18 finAdeleIncl_adeleNorm_eq_mul_star

对 $L$ 的元素，二次扩张的范数是 $y\bar y$。因此在 $L$ 的对角像上，从有限 adèle 的范数再包含回 $L$ 的映射等于 $y\mapsto y\bar y$。两映射连续，且对角像稠密。由目标是 Hausdorff 空间，等式延及全部有限 adèle。 [Lean 源码 · 域范数公式及在稠密子集上的比较](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=20#L18)

### L28 bijective_cmType_restrict

每个实嵌入 $K\hookrightarrow\mathbb R$ 有两个延到 $L$ 的复嵌入，互为共轭。因此每个实位点上方恰有一个 $L$ 的无穷位。CM 型在每一对中选一个代表，代表限制到 $K$ 后就是相应的实嵌入。又因全实域的实嵌入由位点唯一决定，这个限制给出双射。 [Lean 源码 · 位点等价及实位点代表的唯一性](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=30#L28)

## 从 Artin 符号律推出三个结论

### L35 exists_eq_principalIdele_mul_norm

令 $\chi$ 为划出 $L/K$ 的二次 Galois 特征标，$f=\chi\circ\operatorname{Art}$ 为 $K$ 的有限 idèle 群上的二次特征标。因为 $L$ 全虚，$\chi$ 在每个实位的复共轭上都非平凡。Artin 符号律给出，对 $a\in K^\times$，

$$
f(a_f)=1
\quad\Longleftrightarrow\quad
\prod_{\tau:K\hookrightarrow\mathbb R}\tau(a)>0 ,
$$

其中 $a_f$ 是主有限 idèle。另一个全局范数定理说明，$b$ 属于 $f$ 的核恰当且仅当 $b=x_f N_{L/K}(z)$，其中 $x\in K^\times$ 全正，$z$ 为 $L$ 的有限 idèle。 [引用引理 · Artin 的符号律](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean#l134-char_artinmap_principalidele_eq_one_iff) · [引用引理 · 全局核是全正主 idèle 与范数的乘积](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l62-char_artinmap_eq_one_iff) · [Lean 源码 · 将符号律用于 CM 型](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=50#L39)

**共轭不变有限 idèle 的分解。** 若 $t$ 固定于共轭，则由有限 adèle 的 Galois 下降，$t$ 来自 $K$ 的有限 adèle。它的逆也固定，故该原像 $b$ 是 $K$ 的有限 idèle。给定无穷位的符号组 $(s_v)$，乘积为 $1$。若 $f(b)=1$，选符号组 $r_v=s_v$。若 $f(b)=-1$，选 $r_v$ 恰在一个位点为负。要取 $a\in K^\times$ 具有符号 $r_v$，先在 $L$ 中用无穷位的弱逼近取 $y$，使各 $\operatorname{Re}\Phi_v(y)$ 具有指定符号。取 $a=\operatorname{Tr}_{L/K}(y)$，则 $\Phi_v(a)=2\operatorname{Re}\Phi_v(y)$。

这样 $f(a_f)=f(b)$，所以 $b/a_f$ 在 $f$ 的核内。由全局范数定理，$b/a_f=x_fN_{L/K}(z)$，其中 $x$ 全正。包含到 $L$ 后，范数变成 $z\bar z$，得到 $t=(ax)_f z\bar z$。若 $t=1$，则 $b=1$，最初选的就是 $r_v=s_v$，乘全正的 $x$ 不改变这些符号。 [数学证明 · 有限 adèle 的 Galois 下降](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l150-mem_range_finadeleincl_iff) · [Lean 源码 · 弱逼近选符号并应用全局范数定理](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=68#L51)

**范数等式限制主元的符号。** 设 $a\in L^\times$ 固定于共轭且 $a_f z\bar z=1$。于是 $a\in K^\times$。有限 idèle 的包含是单射，所以 $a_fN_{L/K}(z)=1$ 在 $K$ 中成立。范数在 $f$ 的核中，因此 $f(a_f)=1$，再用符号律得 $\prod_v\Phi_v(a)>0$。 [Lean 源码 · 用有限 idèle 包含的单射将等式拉回 $K$](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=70#L65)

**共轭不动位点的分裂特征标。** 设 $w=\bar w$，$v$ 为其下方位点。分裂特征标 $\upsilon$ 在共轭下取逆，且在局部单位上平凡，所以 $\upsilon(\varpi_w)$ 的平方为 $1$。反设它等于 $1$。对集中在 $v$ 的任一 $K$ 的有限 idèle $b$，包含到 $L$ 后只支撑于 $w$，因为该位点在二次扩张中固定于共轭，是 $v$ 上方唯一位点。其 $\upsilon$ 值于是为 $1$。

另一方面，按第一部分将 $b$ 写成 $a_fN(z)$，其中 $a\in K^\times$。$\upsilon$ 在 $z\bar z$ 上平凡，所以前面的 $\upsilon$ 值就是 $\upsilon(a_f)$。主 idèle 上特征标平凡，且无穷部分的值为相位的乘积，故 $\upsilon(a_f)=\prod_\tau\operatorname{sgn}(\tau(a))$。它等于 $1$ 说明实嵌入的乘积为正，所以 $f(a_f)=1$，继而 $f(b)=1$。于是局部 Artin 像在 $\ker\chi$ 内，意味着 $v$ 在 $L/K$ 中完全分裂，与 $w=\bar w$ 矛盾。所以 $\upsilon(\varpi_w)=-1$。 [引用引理 · 局部 Artin 像与分解群](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l116-isplaceoverartinat_trivial_iff_decompgroup_le) · [Lean 源码 · 用局部单位、符号和分解群排除特征标值 $1$](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=78#L71)

[Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=78#L35)
