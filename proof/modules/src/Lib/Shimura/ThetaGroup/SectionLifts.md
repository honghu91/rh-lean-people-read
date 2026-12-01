# 线丛配对、准有限性与截面提升

### L23 locallyQuasiFinite_of_pull_picClass

设 $A$ 在 $S$ 上适当，$B$ 在 $S$ 上分离，$N$ 是 $A$ 上的射影嵌入线性系。若 $f^\ast c=m[N]$ 且 $m\ne0$，则 $N^m$ 仍给出射影嵌入线性系，而 $f:A\to B$ 适当。对 $b\in B$ 的纤维 $V$，$N^m$ 在 $V$ 上的类由 $c$ 沿 $\operatorname{Spec}\kappa(b)$ 拉回得到，故为零。取它的标架并用标架除每个坐标截面，得全局函数 $a_j$，定义 $V\to\mathbb A^{\{j\}}_{\kappa(b)}$。若两个同底测试点的仿射像相同，它们的 $a_j$ 取值全部相同。在各自坐标图上，坐标截面的值是 $a_j$ 乘同一标架，且每张图的对角转移坐标为 $1$。用此坐标归一化，转移坐标的比例判据说明两个点拉回的线性系相同。射影嵌入分离这些点，因此它们在 $A$ 中相等，再由纤维的拉回性质知它们相等。这个仿射坐标映射为单态，且由纤维适当、仿射目标分离可知它适当。适当单态是闭浸入，故 $V$ 仿射。适当且仿射的纤维有限，于是 $f$ 局部拟有限。 [Picard 类为零时取平凡化](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l109-linebundleexists_isframe_of_picclass_eq_zero) · [转移坐标的比例判据](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProjectiveSpace.lean#l187-linebundleislinearsystemext_of_transition_eq_mul) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=37#L23)

### L43 Pic.ParallelogramLaw.pairing_add_add_pairing_sub

写 $F(t)=t^\ast c$ 并展开配对。左边减右边等于
\[
 [F(x+z+y)+F(x+z-y)-2F(x+z)]-[F(x+y)+F(x-y)-2F(x)].
\]
由平行四边形律，两个括号各等于 $2F(y)-2F(0)$，故差为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=44#L43)

### L49 Pic.ParallelogramLaw.pairing_nsmul_left

对 $m$ 作两步归纳。$m=0$ 时配对定义给零，$m=1$ 为恒等。对 $(m+1)x,x,y$ 应用 pairing_add_add_pairing_sub，得到 $\langle(m+2)x,y\rangle+\langle mx,y\rangle=2\langle(m+1)x,y\rangle$。代入两个归纳式即得下一式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=51#L49)

### L53 Pic.ParallelogramLaw.nsmul_class_pairing

拉回在 Picard 群上可加，展开配对的四项，得 $\langle x,y\rangle_{mc}=m\langle x,y\rangle_c$。再用 pairing_nsmul_left。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=54#L53)

### L58 isGroupBaseChange_counit

拉回伴随的余单位给出标准基变换方块。测试对象 $U$ 上，沿余单位复合是基变换伴随点双射的逆。拉回群对象的模结构通过该双射传递，故复合在点上为 $O$ 线性，给出 IsGroupBaseChange。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=59#L58)

### L61 pairing_comm

展开 $\langle x,y\rangle_c=(x+y)^\ast c-x^\ast c-y^\ast c+0^\ast c$。交换 $x,y$ 后，和点相同，两个减项仅互换。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L61)

### L63 pairing_comp

加法态射 $f$ 保持和与零。逐项使用拉回的复合公式，将 $(f^\ast c)$ 在 $x+y,x,y,0$ 上的拉回改为 $c$ 在像点上的拉回，恰得右边。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=64#L63)

### L66 类型类实例 L66

$A\times_S B\to A$ 是 $B\to S$ 的基变换，故适当。再与适当的 $A\to S$ 复合。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L66)

### L68 类型类实例 L68

由 isGroupBaseChange_counit，拉回是群基变换。光滑性和适当性沿底变换保持。对每个原阿贝尔概形公理要求的 $m$，乘 $m$ 与群基变换相容，所构成方块为拉回，原乘 $m$ 的满射性因而传给拉回对象。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=71#L68)

### L76 atPoint_section

沿 $T\to\operatorname{Spec}R\to A$ 拉回 $c$。先在 $\operatorname{Spec}R$ 上取拉回，其 Picard 群因 $R$ 局部而为零，再拉回到 $T$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=77#L76)

### L79 atPoint_zero

零点由底上的零截面复合得到，对该截面应用 atPoint_section。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L79)

### L87 pull_nsmul_eq_sq_smul

$m=0$ 时用 atPoint_zero。对单位态射 $e$，有 $e^\ast c=c$。将平行四边形律用于 $e,e$，得 $[2]^\ast c=4c$。将 pairing_nsmul_left 用于 $e,e$，展开并用 $0^\ast c=0$，得到
\[
 [m+1]^\ast c-[m]^\ast c-c=m([2]^\ast c-2c)=2mc.
\]
代入归纳假设得 $[m+1]^\ast c=(m^2+2m+1)c$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=90#L87)

### L100 IsPullbackVia

要求 $u$ 是 $L'\otimes(f^\ast L)^{-1}$ 的标架，并且对每个截面 $s$，在 $t$ 落在 $L'$ 的第 $i$ 图、$f\circ t$ 落在 $L$ 的第 $a$ 图时，$\Phi(s)$ 的值等于 $u_{i,a}(t)s_a(f\circ t)$。两条件合起来表示先拉回再沿标架给出的同构转移。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=101#L100)

### L105 IsSectionLift

取存在量词，要求有某个标架 $u$ 使 IsPullbackVia 对 $\Phi$ 成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L105)

### L109 IsTranslationLift

在 IsSectionLift 中令源与目标线丛都为 $L$，底映射为 $z$ 的平移。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=110#L109)

### L116 coordSection

取局部函数族 $i\mapsto L.\mathrm{transition}(i,j)$。线性系公理使其满足截面的正则性和转移关系，并在各自相应图外所要求的位置为零，因此定义了 $H^0(L)$ 元素。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source#L116)

### L118 H0_ext

逐个 $i$、测试环和测试点比较。落在第 $i$ 图时，两个分量都具截面正则性，可用假设。其余位置，两分量都由 $H^0$ 的图外条件取零。由外延性得截面相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=120#L118)

### L122 H0_smul

展开 $H^0$ 的标量乘。在测试点 $t$，系数 $a$ 沿复合到 $\operatorname{Spec}R$ 映入测试环，再乘该处截面的值。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=123#L122)

### L125 IsSectionLift.picClass_eq

取提升见证中的标架 $u$。它平凡化 $L'\otimes(f^\ast L)^{-1}$，由 picClass_eq_iff 得 $[L']=f^\ast[L]$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=126#L125)

### L130 pullSections

对 $s$ 的每个局部分量与 $f$ 复合。因 $M=f^\ast L$，原截面的正则性和转移条件随拉回保持，图外条件由图的逆像定义得到。局部求值保持加法。由 $f$ 在 $\phi$ 上，沿 $f\circ t$ 读 $a\in R$ 等于先取 $\phi(a)$ 再沿 $t$ 读，故映射为 $\phi$ 半线性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=132#L130)

### L134 exists_isPullbackVia

给每个 $s$ 用 exists_section_mul，把 $F^\ast s$ 与标架 $u$ 的局部乘积粘成 $N$ 的全局截面。局部公式为 $u_{i,a}s_a(F\circ t)$。它保持加法和 $R$ 标量乘。在这些相交图上用 ext_of_dominant（恒等映射），再用 H0_ext，得到全局线性和所需的提升条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=138#L134)

### L140 exists_isSectionLift

由 picClass_eq_iff 取 $N\otimes(F^\ast L)^{-1}$ 的标架。应用 exists_isPullbackVia，再将该标架作为 IsSectionLift 的存在见证。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=141#L140)

### L145 IsSectionLift.pull_eq_of_coordSection

固定两个重叠图 $i,j$ 及测试点。令 $\alpha$ 为标量 $a$ 在测试环中的像。对各坐标 $k$，提升公式和题设给出 $\alpha L'_{ik}=u_{ij}(f^\ast L)_{jk}$。取 $k=i$ 得 $\alpha=u_{ij}(f^\ast L)_{ji}$，因 $L'_{ii}=1$。代回并消去单位 $u_{ij}$，得 $(f^\ast L)_{jk}=(f^\ast L)_{ji}L'_{ik}$。对所有图套用 ext_of_transition_eq_mul。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=149#L145)

### L154 exists_isSectionLift_coordSection

在 $N$ 的图 $i$ 与 $F^\ast L$ 的图 $a$ 的交上，取 $u_{ia}$ 为 $s_a$ 的第 $i$ 局部函数。转移公式来自 $N$ 截面的转移规则及所给比例关系。某个 $s_j$ 的局部值为单位且是 $u_{ia}$ 的倍数，故 $u_{ia}$ 为单位。这些局部函数给出 $N\otimes(F^\ast L)^{-1}$ 的标架。由 exists_isPullbackVia 构造 $\Phi$，则 $\Phi$ 作用在第 $j$ 坐标上的局部值为 $u_{ia}(F^\ast L)_{aj}$，恰为 $s_j$。用 ext_of_dominant 和 H0_ext 得全局等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=160#L154)

### L162 isSectionLift_pullSections

用 $M=f^\ast L$ 的转移函数给 $M\otimes(f^\ast L)^{-1}$ 取恒等标架。转移函数正则、为单位且满足余循环关系。任何 $s$ 的另一图表达乘上相应转移函数就是本图表达，因此 pullSections 满足该标架的提升公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=164#L162)

### L166 pullSections_coordSection

第 $i$ 坐标的局部分量是相应的转移函数。拉回截面逐项拉回转移函数，正是拉回线性系第 $i$ 坐标。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=167#L166)

### L171 IsSectionLift.comp

取 $\Phi,\Theta$ 的标架 $u,v$。在 $L''$ 的图 $i$、$g^\ast L'$ 的图 $b$ 和 $(f\circ g)^\ast L$ 的图 $a$ 相交处，乘积 $v_{ib}\,g^\ast u_{ba}$ 是单位。$L'$ 的转移因子在两个标架中互逆，故乘积随 $b$ 相容，并按 $L''\otimes((f\circ g)^\ast L)^{-1}$ 的转移规则变化。用 exists_section_mul 与中间覆盖上的平凡截面 $1$ 将其粘为标架 $w$。两次提升的局部公式给出 $\Theta(\Phi(s))_i=w_{ia}(f\circ g)^\ast s_a$，先在中间图上成立，再经 ext_of_dominant 推到整个交集，得到复合提升。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=178#L171)

### L180 IsSectionLift.exists_eq_smul

若两提升由 $u,v$ 给出，则 v.exists_eq_mul 把 $u$ 写成全局函数 $c$ 乘 $v$。在 $X'$ 的零截面取 $c$ 的值，得到 $c_0\in R'$。由 HasConstFunctions，该函数在测试点的值总是 $c_0$ 沿结构映射的像。局部提升公式遂给出 $\Phi(s)=c_0\Psi(s)$，用 ext_of_dominant 和 H0_ext 从局部相交图得到全局等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=183#L180)

### L185 IsSectionLift.injective

若两个截面有相同的提升，则在 $L'$ 的各图与 $f^\ast L$ 各图的交上，它们的拉回值乘同一个标架单位后相等。消去该单位。由 $f$ 拟紧且概形论占优，ext_of_dominant 将拉回上的相等传回 $L$ 的局部图，再用 H0_ext。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean&view=source&end=187#L185)
