# 连续余循环、上边界和函子性

### L17 类型类实例 L17

每个固定标量 $a$ 的数乘映射 $x\mapsto ax$ 从离散空间 $M$ 出发，所以连续。这给出常数数乘连续的实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L17)

### L21 Z1

取连续且满足 $f(gh)=f(g)+\rho(g)f(h)$ 的函数。零函数满足条件。两个这样的函数相加仍连续，展开各自的余循环式并交换中间两项就得到和函数的余循环式。常数数乘连续，并与 $\rho(g)$ 交换，所以也保持余循环式。故这些函数构成子模。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=22#L21)

### L25 d0

在每个 $g$ 上取线性映射 $\rho(g)-\mathrm{id}$，然后取这些映射的积。得到线性映射 $d^0$，其在 $g$ 处的值就是 $\rho(g)m-m$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L25)

### L29 Z2

取连续函数 $f:G^2\to M$，要求 $f(gh,k)=f(g,hk)-f(g,h)+\rho(g)f(h,k)$。零函数满足等式。取任意两个满足条件的函数 $f,f'$ 和标量 $a,b$，$af+bf'$ 连续。由等式各项分别线性，$af+bf'$ 也满足等式，故得到子模。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=31#L29)

### L35 B2

令 $dc(g,h)=\rho(g)c(h)-c(gh)+c(g)$，取所有具有连续原像 $c$ 的这样的函数。零函数取原像 $0$。若 $dc,dc'$ 是两项，则 $a\,dc+b\,dc'=d(ac+bc')$，因为 $\rho(g)$ 线性；原像 $ac+bc'$ 连续，所以这些上边界构成子模。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=37#L35)

### L41 H2

将上边界子模 $B^2$ 沿 $Z^2$ 的包含映射拉回，得到 $Z^2$ 中同时为上边界的子模。对 $Z^2$ 除以这个子模，得到定义中的第二连续上同调模。 [连续二余循环](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l29-z2) · [连续一上链产生的上边界](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l35-b2) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L41)

### L47 pairMapZ1

将 $f$ 送到 $F=u\circ f\circ\phi$。$\phi,f$ 连续，且 $u$ 从离散空间出发，所以 $F$ 连续。用 $\phi(gh)=\phi(g)\phi(h)$ 展开 $f$ 的余循环式，再以 $u\rho(\phi(g))=\rho'(g)u$ 移过作用，得到 $F(gh)=F(g)+\rho'(g)F(h)$。复合与逐点相加交换，故得到加法同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=48#L47)

### L52 pairMapH2

对 $F:G^2\to M$ 取 $F'(h,k)=u(F(\phi(h),\phi(k)))$。由于 $\phi$ 连续、$u$ 从离散空间出发，连续性保留。将 $\phi$ 对积的相容性和 $u$ 的等变性代入 L29 的等式，得 $F'$ 仍为余循环。若 $F=dc$，逐项代入得 $F'=d(u\circ c\circ\phi)$，后者的原像连续。因此子模 $B^2$ 在这项映射下送入新上边界，逐点定义的线性映射下降到商上。 [二余循环的恒等式](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l29-z2) · [第二连续上同调的商模](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l41-h2) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=53#L52)

### L58 actionRep

作用中，每个 $s\in S$ 给出与 $R$ 标量交换的加法自同态，因此给出一个 $R$-线性自同态。作用的单位律与乘法律使这项对应成为幺半群同态。与 $\chi$ 复合便得到表示，$g$ 的作用为 $\chi(g)$ 的作用。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source&end=59#L58)

### L63 charRep

把 $\chi(g)\in R^\times$ 忘却为 $R$ 中的元素，然后按 L58 使用 $R$ 在 $M$ 上的标准标量作用。所以 $g$ 在 $M$ 上按 $\chi(g)$ 数乘。 [作用诱导表示的构造](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l58-actionrep) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean&view=source#L63)
