# 潜在晶态格的配对与局部指数整除

### L26 exists_perfect_pairing

令 $D=\operatorname{Hom}_{\mathbb Z_\ell}(R,\mathbb Z_\ell)$，用 $(a\lambda)(x)=\lambda(ax)$ 定义 $R$ 作用。这与 $\mathbb Z_\ell$ 的标量作用相容。$R$ 有限自由于 $\mathbb Z_\ell$，所以 $D$ 也有限自由于 $\mathbb Z_\ell$，进而有限生成于 $R$。对 $0\ne a\in R$，由 `Algebra.IsAlgebraic.exists_smul_eq_mul`，可取 $c\in R$ 使 $ac$ 是某个非零的 $\mathbb Z_\ell$ 标量。若 $a\lambda=0$，再乘 $c$ 得这个非零标量杀掉 $\lambda$；$\mathbb Z_\ell$ 上无挠，故 $\lambda=0$。这证明 $D$ 在 $R$ 上无挠，因此在离散赋值环 $R$ 上自由。按标量塔乘秩，且 $D$ 与 $R$ 的 $\mathbb Z_\ell$ 秩相同，$D$ 的 $R$ 秩为 $1$。

取 $R$ 线性同构 $t:D\to R$，令 $f=t^{-1}(1)$。给定 $\mathbb Z_\ell$ 线性泛函 $\lambda:L\to\mathbb Z_\ell$，设
$$
\phi_\lambda(x)=t\bigl(a\mapsto\lambda(ax)\bigr).
$$
括号内的 $D$ 值映射由上面的 $R$ 作用知是 $R$ 线性的，故 $\phi_\lambda$ 也是。$t^{-1}(\phi_\lambda(x))=\phi_\lambda(x) f$，在 $1$ 处取值即得 $f(\phi_\lambda(x))=\lambda(x)$。反过来，若 $\lambda=f\circ\phi$ 且 $\phi$ 是 $R$ 线性的，则 $a\mapsto f(\phi(ax))=f(a\phi(x))$ 等于 $\phi(x) f$，应用 $t$ 得 $\phi_\lambda(x)=\phi(x)$。所以两个映射互逆。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean&view=source&end=38#L26)

### L48 IsPotCrys.index_mul_index_dual

记 $d=\operatorname{rank}_{\mathbb Z_\ell}L$、$n=[G_\ell:\operatorname{im}(\mathcal J.\operatorname{toGp})]$。由 `exists_hasJumps`，取 $L$ 的 Hodge–Tate 跳跃多重集 $J$，大小为 $d$。由 $\mathbb Z_\ell(1)$ 值的完美配对和 `jump_eq_of_pairing`，$L'$ 的跳跃是 $u\mapsto-u-1$ 下的像，计入重数。整数 $u$ 与 $-u-1$ 恰有一个为负，故两侧负跳跃总数为 $d$。又 $L'$ 是 $L$ 的 $\mathbb Z_\ell$ 对偶，秩也为 $d$。由两次 `crysCocycles.finrank_eq`，每侧晶态余循环模的秩为 $d$ 加上 $n$ 倍的负跳跃数，两秩相加得 $2d+nd$。两模有限自由，模去 $\ell^m$ 倍数子模的指数各为 $\ell^m$ 的相应秩次幂。相乘即得 $((\ell^m)^d)^{2+n}$。 [Tate 对偶的跳跃公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l119-jump_eq_of_pairing) · [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean&view=source&end=54#L48)

### L61 IsPotCrys.relIndex_dvd_of_orthogonal

令 $\Gamma$ 通过 $\mathcal J.\operatorname{toGp}$ 作用在 $\overline{\mathbb Q}_\ell^\times$ 上。记 $C=Z_f(L)$、$C'=Z_f(L')$，$A$ 为 $q$ 在 $C$ 上的逐点归约像，$H_0=H\cap C'$。以下单位系数群按加法记号书写。令 $\nu$ 为先模 $\ell^m$ 再用 `zmodPowToUnits` 的映射 $\mathbb Z_\ell\to\mu_{\ell^m}$。

**对偶归约。** 定义 $r:L'\to V^\vee$，其中 $V^\vee=\operatorname{Hom}(V,\overline{\mathbb Q}_\ell^\times)$，令 $r(x)(q(y))=\nu(b(x,y))$。因 $\ker q=\ell^m L$，右边只依赖 $q(y)$。$x\in\ker r$ 当且仅当线性泛函 $b(x,-)$ 的每个值都可被 $\ell^m$ 整除。逐点除以 $\ell^m$ 得唯一线性泛函（因 $\ell^m\ne0$），再用 $b$ 的同构性，得 $\ker r=\ell^m L'$。又 $q$ 满射，故 $|V|=(\ell^m)^d$，其中 $d$ 为 $L$ 的 $\mathbb Z_\ell$ 秩。$L'$ 的秩也是 $d$，而 $|V^\vee|=|V|$，因为在代数闭域中有全部所需单位根。因此 $r$ 满射。凡 $L,L'$ 的一对作用维持 $b(gx,gy)=\chi(g)b(x,y)$ 且使 $q$ 等变，都会使 $r$ 等变：在遍及 $V$ 的 $q(gy)$ 上求值，得到 $\nu(\chi(g)b(x,y))=g\,\nu(b(x,y))$，这是 `map_cyclotomicGp_smul`。

**在开子群上达到杯积上界。** 取开正规子群 $Q$ 逐点固定有限模 $V$。由 `DiscreteModule.exists_open_sylow`，取 $U$ 为 $\Gamma/Q$ 的一个 Sylow $\ell$ 子群的原像，于是 $[\Gamma:U]$ 与 $\ell$ 互素，且每个 $U$ 元素有某个 $\ell$ 幂次落入 $Q$。限制到 $U$ 的 $\mathcal J.\operatorname{toGp}$ 仍为开嵌入。由 `exists_jump_bound`，取 $L'|_U$ 的跳跃绝对值上界 $a$。令 $N=(a+1)|\operatorname{Perm}(V)|$，将 $L$ 及 $L'$ 的作用分别乘 $\chi^N$ 与 $\chi^{-N}$，记所得格为 $M,M'$。由 `IsAdmissible.tate_twist`，二者仍潜在晶态；相反的扭转使 $b$ 的等变公式保持。$\chi^N$ 在 $V$ 上平凡，因为标量单位的置换的阶整除 $|\operatorname{Perm}(V)|$。故 $q$ 对新作用仍等变，上一步也给出 $r$ 对新作用等变。由 `jump_twist_cyclotomicGp`，$M'|_U$ 的跳跃等于原跳跃平移 $N$，全部为正。

用 $q,r$ 归约 $M,M'$ 在 $U$ 上的晶态余循环，分别得 $W',X'$。为证两者正交，任取 $c\in Z_f(M'|_U)$。正跳跃条件由 `exists_coboundary_eq_smul` 给出非零 $\lambda\in\mathbb Z_\ell$ 与 $y\in M'$，使 $g y-y=\lambda c(g)$。乘 $\lambda$ 单射，由 `QZ.exists_extend` 取加法映射 $E$ 使 $E(\lambda z)=\nu(z)$。因 $\lambda$ 与 $\ell^i$ 相差一个单位，$E$ 被 $\ell^{i+m}$ 杀掉，故可在这些值上用 `map_cyclotomicGp_smul`。给定 $w\in Z_f(M|_U)$，取一上链 $B(g)=E(b(y,w(g)))$，其连续性由 `continuous_comp` 及前述素数幂消去条件。由 $w(gh)=w(g)+g w(h)$ 及 $b$ 的等变性，得到下式。
$$
\begin{aligned}
(\delta B)(g,h)
 &=E\bigl(b(g y,g w(h))-b(y,g w(h))\bigr)\\
 &=E\bigl(\lambda b(c(g),g w(h))\bigr)
 =\nu\bigl(b(c(g),g w(h))\bigr).
\end{aligned}
$$
这正是相应杯积，因此其类为零。

在 $U$ 的局部固定域，$\mathcal O/\ell\mathcal O$ 的基数为 $\ell^{n_U}$，其中 $n_U=[G_\ell:\mathcal J(U)]$。这是将 $\mathbb Z_\ell/\ell$ 的基数用 `IsLocalGalois.of_finite` 按局部扩张次数提升所得。$\ell$ 的幂杀掉 $V$，$Q\cap U$ 固定它，且 $U$ 中每个元素有某个 $\ell^k$ 次幂进入 $Q\cap U$。由 `card_mul_card_le_of_orthogonal`，在 $U$ 上任何正交对的基数乘积至多为 $|V|^{2+n_U}$。另一方面，`ker_reducedCocycle` 把每个归约像的基数认作晶态余循环模的 $\ell^m$ 倍数子模的指数。由 `index_mul_index_dual`，$|X'||W'|=|V|^{2+n_U}$，达到这项上界。 [杯积正交对的基数上界](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l202-card_mul_card_le_of_orthogonal) · [两个晶态余循环模的指数乘积](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean#l48-ispotcrysindex_mul_index_dual)

**回到 $\Gamma$ 并比较指数。** 令 $X,W$ 为扭转格在 $\Gamma$ 上的晶态余循环归约像。由满射的 $r,q$ 和 `holdsCorestrictions`，它们包含相应上边界，并包含 $X',W'$ 每个元素的一项转移。又 $|V|$ 为 $\ell$ 的幂，与 $[\Gamma:U]$ 互素。取 $Y$ 为原格 $C'$ 中 $H_0$ 的 $r$ 归约像。由 `DiscreteModule.local_duality_card_dvd`，$|Y^\perp||Y|\mid |W||X|$，后者按前述归约计数等于 $P=|V|^{2+[G_\ell:\mathcal J(\Gamma)]}$。

对 $s\in A\cup S$，使用给定的提升 $q\circ a=s$。对 $c\in H_0$，由 $r$ 的公式及等变性，假设中的上边界就是 $s$ 与 $r\circ c$ 的杯积在余循环层面的表达。交换杯积顺序只改变符号，由 `cupProduct_flip`，相应上同调类仍为零。因此 $A+S\le Y^\perp$，这里把余循环嵌入所有函数。由有限群的子群计数，$|A+S|=|A|[S:S\cap A]$，故
$$
|A||Y|\,[S:S\cap A]\ \mid\ P.
$$
原格也满足同一配对，故用 `index_mul_index_dual` 知 $P$ 等于 $|A|$ 乘以 $C'$ 的整个归约像的基数。该整个像中 $Y$ 的指数整除 $[C':H_0]$，因为 $C'/H_0$ 满射到相应商群。因此 $P\mid |A||Y|\,[C':H_0]$。$P>0$，且 $|A||Y|$ 非零，消去这个公因子即得要求的相对指数整除。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean&view=source&end=132#L61)
