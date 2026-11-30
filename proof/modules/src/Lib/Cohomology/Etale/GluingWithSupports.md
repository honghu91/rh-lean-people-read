# 带支集的上同调类与粘合

### L14 relFreeAb.restrict

将 $A$ 包含进 $B$。因 $A$ 中落在 $U$ 的点仍落在 $B\cap U$，生成元映射在取相对自由阿贝尔群商后有定义。这就是从 $\mathbb Z[A]/\mathbb Z[A\cap U]$ 到 $\mathbb Z[B]/\mathbb Z[B\cap U]$ 的自然映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=15#L14)

### L23 relFreeAb.exists_glued_class

记 $H_U^n(A)$ 为相对自由阿贝尔群对象 $\mathbb Z[A]/\mathbb Z[U\cap A]$ 关于系数对象 $F$ 的 $n$ 次上同调。设有限多片 $W_i$ 属于一个对交封闭的子函子族 $\mathcal S$，其中每个 $A\in\mathcal S$ 都满足 $H_U^n(A)=0$（$n<d$）。给定在两两交上限制相等的 $d$ 次类，并假设 $U\cup\bigcup_iW_i$ 对 $F$ 上同调稠密。对两个子函子 $A,B$，相对自由群的 Mayer–Vietoris 短正合列可逐点验证。交中的生成元以 $(x,-x)$ 进入直和，直和的两部分相加后映到并，$U$ 中的生成元都取零。因此有正合段
$$
H_U^{n-1}(A\cap B)\longrightarrow H_U^n(A\cup B)
\longrightarrow H_U^n(A)\oplus H_U^n(B)
\longrightarrow H_U^n(A\cap B),
$$
最后一箭头是两限制之差，$n=0$ 时第一项取零。

按片数同时归纳两个命题。在次数 $n\le d$，并上的类由各片限制唯一决定。在次数 $d$，相容的各片类有共同提升。空并的相对自由群为零。归纳时取 $A=W_0$、$B=\bigcup_{i>0}W_i$。$B$ 上的命题由归纳假设。$A\cap B$ 是 $W_0\cap W_i$ 的并，对交封闭性使归纳假设同样适用。若 $0<n\le d$，这些交片的 $n-1$ 次群均为零，故 $H_U^{n-1}(A\cap B)=0$。由正合性，并上的类在 $A,B$ 上的限制决定其本身，这给出唯一性。对粘合，先在 $B$ 上粘合后面的片。所得类与 $x_0$ 的限制之差在每个交片为零，由交上的唯一性，它们在整个 $A\cap B$ 上相等。正合性给出并上的提升。最后由稠密假设，`excision` 使 $H_U^d(V)\to H_U^d(\bigcup_i W_i)$ 为同构，故可将该提升拉回 $V$。 [相对上同调的切除同构](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean#l134-relfreeabexcision) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=47#L23)

### L51 relFreeAb.prod

所求映射从 $\mathbb Z[V\times X]/\mathbb Z[(U\times X)\cup(V\times W)]$ 到 $(\mathbb Z[V]/\mathbb Z[U])\otimes(\mathbb Z[X]/\mathbb Z[W])$。在生成元上令 $(x,y)$ 映到 $[x]\otimes[y]$。当 $x\in U$ 或 $y\in W$，相应张量因子在相对商中为零，故映射消去分母的生成元。由余核泛性质下降到相对自由群。生成元映射与子函子的限制映射相容，故构造自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=54#L51)
