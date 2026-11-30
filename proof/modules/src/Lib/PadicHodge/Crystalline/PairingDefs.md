# 晶格的对偶和张量对 Frobenius 的影响

### L19 Lift.InClass.of_cyclotomic_pow

若群作用为 $\chi^c$ 的标量作用，圆分扭转的可容许性引理适用于所给滤子。圆分扭转的跳跃公式给每个跳跃都是 $-c$，按格秩重复，所以非零重数的权落在该单元素集合中。取空的消去关系，最后的条件自动成立。 [圆分扭转的可容许性](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l106-isadmissible_of_cyclotomicgp_zpow) · [圆分扭转的跳跃](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l132-hasjumps_of_cyclotomicgp_zpow) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=21#L19)

### L25 Lift.jump_tateDual

设 $L$ 潜在晶。Tate 对偶与 $L$ 的求值是完美 $O$ 线性配对，满足 $\langle g\lambda,gx\rangle=\chi(g)\langle\lambda,x\rangle$。对配对跳跃公式取扭转指数 $1$，得对偶的权 $u$ 的重数等于原格的 $-u-1$ 的重数。 [完美配对比较跳跃](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l119-jump_eq_of_pairing) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=26#L25)

### L33 Lift.InClass.of_jointly_injective

设 $O$ 是在 $\mathbb Z_p$ 上有限的整环。有限族 $f_i$ 等变且共同核为零，各目标格沿 $\operatorname{nearOne}\sqcup F$ 可容许，故 $Y$ 沿同一滤子可容许。对 $Y$ 的任一非零重数的跳跃，联合单射的跳跃引理给某个目标格也有该跳跃，故它落在指定的 $U$ 中。对满足 $K(s,Q)$ 的惯性 Weil 对，多项式 $Q$ 消去所有目标格。将各 $f_i$ 限制为 $\mathbb Z_p$ 线性，联合单射传递消去性质到 $Y$。 [联合单射传递可容许性](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l107-isadmissibleof_jointly_injective) · [联合单射检测跳跃](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l173-exists_jump_of_jointly_injective) · [联合单射传递消去性质](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l175-iskilledbyof_jointly_injective) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=38#L33)

### L43 Lift.InClass.dual

Tate 对偶的求值配对的目标扭转指数为 $1$。配对引理给对偶沿同一滤子可容许，且原格上消去 $(s,0)$ 的多项式在对偶上消去 $(s^{-1},0)$。惯性对取逆仍是惯性对，故消去关系变为 $K(s^{-1},Q)$。由 Tate 对偶的跳跃公式，对偶权 $u$ 有非零重数时原格的 $-u-1$ 在 $U$ 中，因此对偶允许权为把 $U$ 的每个权送到 $-u-1$ 的像。 [完美配对给对偶的可容许性及消去性质](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l234-isadmissibleof_pairing) · [Tate 对偶的跳跃公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean#l25-liftjump_tatedual) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=45#L43)

### L50 Lift.InClass.tensor

纯张量映射 $Y\times L\to Y\otimes_O L$ 等变，限制标量后其诱导的张量映射仍满射。于是用双线性映射的可容许性引理，将两格沿同一滤子的可容许性传给张量积。 [双线性映射传递可容许性](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l212-isadmissibleof_bilinear)

固定嵌入 $g$，分别取两格的 Hodge–Tate 标架，行权为 $k_i,l_j$。在两个标架等式均成立的单位元邻域，张量积的表示矩阵及两个逆标架的合成都取 Kronecker 积。逐项相乘，圆分特征的指数相加，得到行权 $k_i+l_j$ 的等式。由逆标架的行给跳跃公式，张量积的每个跳跃来自某对 $(i,j)$ 的和。因 $k_i,l_j$ 分别是原两格的跳跃，和落在允许集合的相加像。消去关系取空关系。 [逆标架各行决定跳跃](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l136-hasjumps_of_rows) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=60#L50)

### L64 Lift.exists_isKilledBy_tateDual_tensor

由两格的类条件，$q,r$ 分别消去两格在 $(s,0)$ 的线性 Frobenius。令
$$
A=\mathbb Z_p[X]/(q)\otimes_{\mathbb Z_p}\mathbb Z_p[X]/(r),\qquad t=\bar X\otimes\bar X .
$$
首一性使两个商分别有幂基，故 $A$ 有秩 $\deg(q)\deg(r)$ 的乘积基。取乘 $t$ 的矩阵的特征多项式 $e$。它首一且有要求的次数界，Cayley–Hamilton 应用于 $1\in A$ 给 $e(t)=0$。

写 $\beta_Y,\beta_L,\beta$ 分别为两格及其张量积在 $(s,0)$ 的线性 Frobenius。固定 $a\in Y,b\in L$，将商中的纯张量 $u(\bar X)\otimes v(\bar X)$ 送到 $u(\beta_Y)(1\otimes a)$ 和 $v(\beta_L)(1\otimes b)$ 的周期配对，得到线性映射。用首一余式构造它，因 $q,r$ 分别消去相应算子，求值与代表元无关。对 $t^n$，把周期配对的 Frobenius 相容性用于 $(s^n,0)$，并用 Frobenius 幂公式，得到值 $\beta^n(1\otimes(a\otimes b))$。于是 $e(t)=0$ 映为 $e(\beta)(1\otimes(a\otimes b))=0$。这些元素在周期环上线性张成，故 $e$ 消去张量格。由张量积的类条件得其潜在晶性，再以该消去性质作其消去关系，用 Tate 对偶引理传到对偶上的 $(s^{-1},0)$。 [周期配对与线性 Frobenius 相容](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l220-linearfrob_basechangepairing) · [线性 Frobenius 的幂公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l146-linearfrob_pow) · [张量积的类条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean#l50-liftinclasstensor) · [Tate 对偶的类条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean#l43-liftinclassdual) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FPairingDefs.lean&view=source&end=81#L64)
