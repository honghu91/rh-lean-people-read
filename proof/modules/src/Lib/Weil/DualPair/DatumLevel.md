# Weil 有限向量的开稳定群

### L12 exists_level_pairWeil

设 $f$ 在 $\operatorname{Hom}(S,T)$ 的 Weil 数据空间的有限部分。有限阿代尔上的两个酉群作用通过连续同态 $(k,k')\mapsto(h\mapsto k'hk^{-1})$ 作用到矩阵空间。Weil 算子还乘由行列式组成的特征标 $b(\det k)^{-1}a(\det k')$。 [Lean 源码 · 有限双群作用与行列式因子](/?file=src%2FLib%2FWeil%2FDualPair%2FDatumLevel.lean&view=source&end=19#L12)

有限向量由有限模型单位元的某个邻域固定，沿上述连续同态拉回，得到固定 $f$ 的邻域。行列式特征标在单位元附近等于 $1$，将两邻域相交即可让整个 Weil 作用固定 $f$。非阿基米德群的积在单位元有由开子群乘积组成的邻域基，故可取开子群 $K,K'$，使每个 $(k,k')\in K\times K'$ 固定 $f$。 [有限部分的局部固定性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l65-spaceeventually_omega_eq_self) · [特征标在单位元附近取 $1$](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l358-char_eventually_eq_one) · [Lean 源码 · 拉回邻域并取其中的乘积开子群](/?file=src%2FLib%2FWeil%2FDualPair%2FDatumLevel.lean&view=source&end=19#L15)
