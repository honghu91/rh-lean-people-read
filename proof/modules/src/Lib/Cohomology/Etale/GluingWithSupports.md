# 带支集的上同调类与粘合

### L14 relFreeAb.restrict

将 $A$ 包含进 $B$。因 $A$ 中落在 $U$ 的点仍落在 $B\cap U$，生成元映射在取相对自由阿贝尔群商后有定义。这就是从 $\mathbb Z[A]/\mathbb Z[A\cap U]$ 到 $\mathbb Z[B]/\mathbb Z[B\cap U]$ 的自然映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=15#L14)

### L23 relFreeAb.exists_glued_class

记 $H_U^n(A)$ 为相对自由阿贝尔群 $\mathbb Z[A]/\mathbb Z[U\cap A]$ 的 $n$ 次上同调。对两个子函子 $A,B$，相对自由群的 Mayer–Vietoris 短正合列逐点成立。交中的生成元以 $(x,-x)$ 进入两项之和，其和映射到并，$U$ 中的生成元全取零。这与源码中两次使用 `shortExact_triple` 后作切除得到的商相同。因此在上同调有正合段
$$
H_U^{n-1}(A\cap B)\longrightarrow H_U^n(A\cup B)
\longrightarrow H_U^n(A)\oplus H_U^n(B)
\longrightarrow H_U^n(A\cap B),
$$
最后一箭头是两限制之差，$n=0$ 时第一项取零。

按片数同时归纳两个命题。在次数 $n\le d$，并上的类由各片限制唯一决定。在次数 $d$，相容的各片类有共同提升。空并的相对自由群为零。归纳时取 $A=W_0$、$B=\bigcup_{i>0}W_i$。$B$ 上的命题由归纳假设，$A\cap B$ 上的唯一性也可对 $W_0\cap W_i$ 应用归纳假设，因为该类对交封闭。若 $0<n\le d$，其 $n-1$ 次各片群均为零，故 $H_U^{n-1}(A\cap B)=0$。所以正合段中 $H_U^n(A\cup B)$ 到两项之和的映射单射，完成唯一性。对粘合，先在 $B$ 上粘合后面的片。它与 $x_0$ 的限制之差在每个交片为零，所以由交上的唯一性，它们在整个 $A\cap B$ 相等。正合性给出并上的提升。最后由稠密假设，`excision` 使 $H_U^d(V)\to H_U^d(\bigcup_i W_i)$ 为同构，故可将该提升拉回所需的 $V$ 上的类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=47#L23)

### L51 relFreeAb.prod

在自由阿贝尔群的生成元上令 $(x,y)$ 映到 $[x]\otimes[y]$。当 $x\in U$ 或 $y\in W$，相应的一个张量因子在相对商中为零，故映射杀掉分母的生成元。由余核泛性质下降到相对自由群，且整个构造自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FGluingWithSupports.lean&view=source&end=54#L51)
