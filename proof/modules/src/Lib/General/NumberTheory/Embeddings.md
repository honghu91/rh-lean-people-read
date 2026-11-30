# 复嵌入的共轭配对

## 共轭嵌入与根

### L12 conjugate_ne_self

若复嵌入 $\sigma:E\hookrightarrow\mathbb C$ 与其复共轭相等，则 $\sigma(x)=\overline{\sigma(x)}$ 对所有 $x$ 成立。它的像将落在 $\mathbb R$，给出实嵌入，与 $E$ 全虚矛盾。 [Lean 源码 · 用全虚性排除自共轭嵌入](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean&view=source#L12)

### L14 prod_embeddings_eq_prod_pairs

将 $E$ 的复嵌入按它们给出的无穷位分组。固定一个位点 $v$，其代表是选定的 $\Phi_v$ 和其共轭 $\overline{\Phi_v}$。上一条说明二者不同，同位点的判据说明只有这两个代表。对任一取值于交换幺半群的函数 $F$，将有限乘积按这些大小为二的纤维重排，便有

$$
\prod_{\sigma:E\hookrightarrow\mathbb C} F(\sigma)
= \prod_v F(\Phi_v)\,F(\overline{\Phi_v}).
$$

加法版本将有限乘积改为有限和。 [Lean 源码 · 对位点映射按纤维重排](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean&view=source&end=16#L14)

### L19 roots_map_conjugate

将 $P$ 的系数先经 $\sigma$ 嵌入再取复共轭，等同于将 $P$ 沿共轭嵌入送到 $\mathbb C[X]$。非零复多项式在 $\mathbb C$ 中分裂，对其线性因子逐项取共轭，将每个根送到共轭根并保留重数。因此所得的根的多重集正是原根多重集逐项取共轭。零多项式的两边按定义均为空多重集。 [Lean 源码 · 系数映射的复合及根的多重集](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FEmbeddings.lean&view=source&end=20#L18)
