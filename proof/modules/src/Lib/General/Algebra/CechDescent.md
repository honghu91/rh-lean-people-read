# 长正合列的图追踪与 Čech 下降

### L14 LongExactSeq

给出三族阿贝尔群 $A_n,B_n,C_n$，每个次数的箭头 $f_n:A_n\to B_n$、$g_n:B_n\to C_n$ 及连接箭头 $\delta_n:C_n\to A_{n+1}$。要求 $f_0$ 单射，并要求三对相邻箭头的像等于后一个箭头的核。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=21#L14)

### L25 LongExactSeq.Hom

对长正合列各项指定同次数的加群同态 $a_n,b_n,c_n$。三个字段分别要求 $f_n,g_n,\delta_n$ 的对应方块交换，连接方块使用 $a_{n+1}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=29#L25)

### L33 LongExactSeq.rotate

向序列开头插入零群。新次数 $n$ 的三项依次是 $C_{n-1},A_n,B_n$，约定 $C_{-1}=0$。新起始箭头为零群的包含，在 $A_0$ 处由 $f_0$ 单射正合，其余正合性正是原序列的三条条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=35#L33)

### L37 LongExactSeq.Hom.rotate

旋转后第一项在次数零的映射是零群之间的唯一箭头，其余次数用 $c_{n-1}$，第二、三项用 $a_n,b_n$。次数零处的新方块平凡，其他方块依次使用原连接、第一和第二箭头的自然性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=38#L37)

### L48 BijectiveUpTo

在每个次数 $n$，若 $2n<r$ 则要求 $f_n$ 单射，若 $2n+1<r$ 则要求其满射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source#L48)

### L50 forall_bijective_iff_bijectiveUpTo

若每个 $f_n$ 双射，则任意 $r$ 的要求成立。反过来，固定 $n$ 并取 $r=2n+2$，两项要求同时生效。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=51#L50)

### L53 BijectiveUpTo.congr

交换条件给 $b_n\circ f_n=g_n\circ a_n$。因 $a_n,b_n$ 双射，逐次数比较，单射性及满射性分别等价，故每个阈值条件都保留。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=56#L53)

### L58 Comparison.bijective_iff_of_comm_sq

把交换条件读成 $f'\circ g=g'\circ f$。由 $g,g'$ 双射，可分别消去复合中的 $g,g'$，得到两者双射性等价。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=60#L58)

### L62 LongExactSeq.exact_of_shortComplex_exact

用阿贝尔群范畴的 ab_exact_iff_function_exact，将范畴正合改写为像等于核。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=63#L62)

### L67 LongExactSeq.contravariant

对短正合列取第一变量的 Ext 长正合列，三项从商、中间、子对象依次取 $\operatorname{Ext}^n(-,F)$。前两箭头是 H.map，连接映射由扩张类在左边作 Yoneda 复合。零次首箭头单射由商箭头为满射及 precomp_mk₀_injective_of_epi 给出。三处正合分别用 contravariant_sequence_exact₂'、contravariant_sequence_exact₁'、contravariant_sequence_exact₃'，再改写为加群层面的正合。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=71#L67)

### L75 LongExactSeq.covariant

在第二变量取 $\operatorname{Ext}^n(N,-)$，按子对象、中间、商排列，前两箭头是推前，连接是右合扩张类。首个单射由子对象箭头为单射及 postcomp_mk₀_injective_of_mono 给出。其余三处用 covariant_sequence_exact₂'、covariant_sequence_exact₃'、covariant_sequence_exact₁'。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=78#L75)

### L80 LongExactSeq.Hom.bijective_succ_family

若 $x\in A_{n+1}$ 的所有 $a_i$ 像为零，从 $\delta$ 的满射性写 $x=\delta(w)$。每个 $c_i(w)$ 被 $\delta_i'$ 杀掉，故可写成 $g_i'(v_i)$。由 $b$ 到积的满射性，选一个 $z$ 同时给出所有 $v_i$。交换性和 $c$ 到积的单射性给出 $w=g(z)$，故 $x=0$。反过来，给目标 $A_{n+1}'$ 的一个族，分别沿各 $\delta_i'$ 取原像，再沿到积的 $c$ 取一个共同原像 $w$。$\delta(w)$ 由交换性映到所给族，故满射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=85#L80)

### L87 LongExactSeq.Hom.eq_zero_of_delta_eq_zero

由 $\delta(x)=0$ 写 $x=g(z)$。交换性及 $c(x)=0$ 给出 $g'(b(z))=0$，故 $b(z)=f'(w')$。沿满射 $a$ 取 $w$ 提升 $w'$，再由 $b$ 单射推出 $z=f(w)$，故 $x=gf(w)=0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=89#L87)

### L91 LongExactSeq.Hom.exists_preimage_mod_f

由交换性，$a_{n+1}(\delta x)=\delta'(c x)=\delta'g'y=0$。单射性给出 $\delta x=0$，故可取 $z$ 使 $gz=x$。交换性使 $g'(y-bz)=0$，由正合取 $w$ 使 $y-bz=f'w$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=94#L91)

### L96 LongExactSeq.Hom.exists_preimage

由 exists_preimage_mod_f 写 $y=bz+f'w$ 且 $gz=x$。沿 $a_n$ 提升 $w$ 为 $w_0$，用 $z+f w_0$。它的 $b$ 像是 $y$，而 $gf=0$ 保持 $g$ 像为 $x$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=99#L96)

### L105 LongExactSeq.Hom.four_lemma

若 $2n<r$，对 $x$ 满足 $a_nx=0$，由 $b_n$ 单射先得 $f_nx=0$。在 $n=0$ 直接用 $f_0$ 单射。在 $n>0$，对片段 $B_{n-1}\to C_{n-1}\to A_n\to B_n$ 用 eq_zero_of_delta_eq_zero。所需的 $b_{n-1}$ 满射及 $c_{n-1}$ 单射由两个阈值给出，故 $x=0$。

若 $2n+1<r$，给定目标 $y\in A_n'$，由 $b_n$ 满射先提升 $f_n'y$。对片段 $C_{n-1}\to A_n\to B_n\to C_n$ 用 exists_preimage。所需的 $c_n$ 单射来自 $2n<r-1$，$c_{n-1}$ 满射亦由阈值给出。次数零时前一项为零群，其满射条件自动满足。得到 $y$ 的 $a_n$ 原像。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=109#L105)

### L111 LongExactSeq.Hom.five_lemma

若 $b,c$ 在所有次数双射，则对每个 $r$ 用 four_lemma，得 $a$ 各次双射。若 $a,c$ 各次双射，将长正合列和其态射旋转两次。新的第二、三项分别为移位的 $c$ 和 $a$，补上的零项仍双射。用相同的 four_lemma 推出移位的 $b$ 各次双射，于是 $b_n$ 在新次数 $n+1$ 双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=115#L111)

### L123 LongExactSeq.f_injective_of_g_surjective

若 $n=0$，直接使用 $L.\mathrm{injective\_f}$。若 $n=m+1$，由于 $g_m$ 满射且 $\delta_mg_m=0$，$\delta_m$ 为零，由 $\ker f_n=\operatorname{im}\delta_m$ 得 $f_n$ 单射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=125#L123)

### L127 Comparison.pull_hom_contravariant

写出比较的限制、系数推前和空间拉回。短正合列的态射 $\tau$ 的两个方块给出 $f,g$ 的交换性。连接项由扩张类的左 Yoneda 复合给出，限制保持扩张类，ShortExact.extClass_naturality 与结合律给出连接方块。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=129#L127)

### L131 Comparison.pull_hom_covariant

对固定的源端箭头 $\alpha$ 以及三条系数箭头分别作比较拉回。短正合列态射 $\tau$ 的两个方块给出前两条交换等式。连接方块由 ShortExact.extClass_naturality，把伸长类与对应的系数箭头交换，再用 Yoneda 结合律。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=133#L131)

### L135 isCohomEquiv_iff_subsingleton

在反变长正合列中，沿 $S.f$ 的箭头是 $g_n$。若每个 $g_n$ 双射，则这些拉回的满射性使每个 $\delta_n=0$。由正合知 $f_n$ 单射，零次的单射由序列起始条件给出。各拉回的单射性又使 $f_n$ 的像为零，故每个 $\operatorname{Ext}^n(S_3,F)$ 都为零。反过来，若这些群全为零，则 $g_n$ 的前一项与后一项均为零，由正合知 $g_n$ 双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=138#L135)

### L142 isCohomEquiv_quotient_of_acyclic

在反变长正合列中，$S_1$ 的 Ext 都为零，故从 $S_3$ 到 $S_2$ 的箭头的后继为零，且前一阶来自 $S_1$ 的像为零。由正合，该箭头满射且单射，零次用首个单射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=144#L142)

### L152 IsClosedClass

闭合类要求包含恒等箭头等于零的对象。对任一短正合列，若核项属于该类，则要求中间项属于该类当且仅当商项属于该类。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=153#L152)

### L155 IsClosedClass.iff_of_isIso

对同构 $M\to N$ 取它与核组成的短正合列。核是零对象，属于闭合类。对该列用闭合性，得到 $P(M)\leftrightarrow P(N)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=156#L155)

### L158 H.subsingleton_of_id_eq_zero

任一 Ext 类均等于在源端与恒等的零次类复合。由 $\mathrm{id}_N=0$，这个复合为零，故任意两类相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=159#L158)

### L163 StepwiseFourLemma

要求对任意短正合列和任意阈值 $r$，若中间项满足前 $r$ 个条件且核项满足前 $r-1$ 个条件，则商项满足前 $r$ 个条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=165#L163)

### L170 Devissage

在 StepwiseFourLemma 的逐步条件之上，要求比较在所有次数双射的对象组成 IsClosedClass。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=171#L170)

### L176 Comparison.devissage

将任意短正合列分别用两个正合函子映射，再由 $\eta$ 及 Comparison.pull_hom_contravariant 构造两反变长正合列的态射。应用 four_lemma 得逐步条件，应用 five_lemma 得闭合类的短正合条件。若原对象的恒等箭头为零，函子保零箭头使两侧也如此。由 H.subsingleton_of_id_eq_zero 两个 Ext 群都只有零元，故比较双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=181#L176)

### L185 类型类实例 L185

零级 Čech 纤维幂是一个元素的元组，所有分量像相等的条件自动满足。取唯一分量的投影与构造单元素元组互逆，逐对象双射给出同构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=186#L185)

### L191 cech_descent_step

令 $R$ 把像中的点 $y$ 与满足 $p(x)=y$ 的点 $x$ 配对。具有 $m+1$ 个见证的点等同于第 $m$ 级 Čech 点：忘掉 $y$，逆向用第一个分量的像恢复 $y$。记 $C_i$ 为 $i$ 个见证的自由阿贝尔函子，$Q_i=C_i/\partial C_{i+1}$。由 shortExact_cokerBoundary，对每个 $i$ 有 $0\to Q_{i+1}\to C_i\to Q_i\to0$。

对条件数 $k$ 归纳，证明若所有 Čech 层满足前 $k$ 个条件，则所有 $Q_i$（$i\ge2$）也满足。$k=0$ 时条件为空。若 $k$ 增一，由归纳假设，$Q_{i+1}$ 满足少一个条件。中间项 $C_i$ 与相应 Čech 项的自由阿贝尔函子同构。把同构代入短正合列以应用 StepwiseFourLemma，得 $Q_i$ 的前 $k$ 个条件。这里同构用于换写正合列的项。

由于像中每个点都有至少一个见证，零见证层的每个生成元是边界，故 $Q_0=0$。这使 $Q_1\to C_0$ 为同构，而 $C_0$ 是像的自由阿贝尔函子。又 $C_1$ 对应单因子 Čech 层，即 $E$。于是将 $0\to Q_2\to C_1\to Q_1\to0$ 写在这些同构下，用 $E$ 上的前 $r$ 个条件与 $Q_2$ 上的前 $r-1$ 个条件，再用一次逐步引理。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=205#L191)

### L210 Devissage.bijective_range_of_cech

由零级 Čech 层与 $E$ 的同构及 IsClosedClass.iff_of_isIso，$E$ 的自由阿贝尔函子上各次双射。固定任意 $r$，用 cech_descent_step，把第 $r$ 个阈值用于 $E$，用 $r-1$ 用于所有 Čech 层。再由 forall_bijective_iff_bijectiveUpTo 得到像上的各次双射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=212#L210)

### L216 IsCover

取像子函子到 $Y$ 的包含，施加自由阿贝尔群函子，要求该箭头对系数 $F$ 在各次诱导双射的上同调拉回。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source#L216)

### L218 IsPointwiseSurjective.isCover

若 $p$ 逐对象满射，其像是整个 $Y$，故像包含为同构。用 IsCohomEquiv.of_isIso。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FCechDescent.lean&view=source&end=220#L218)
