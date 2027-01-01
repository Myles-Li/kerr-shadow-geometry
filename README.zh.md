# 克尔黑洞阴影的圆盘几何与面积界

[English](README.md)

[阅读预印本](manuscript/paper.pdf) · [面积定理](lean/Kerr/Main.lean#L139) · [Lean 核验范围](lean/VERIFICATION.md) · [复现](#reproduction) · [重新编译论文](manuscript/BUILD.md)

旋转黑洞能捕获一束平行光中的多大一部分？在真空几何光学中，来自克尔时空某个渐近平坦外部区域的光线，在平坦的碰撞参数平面上界定出一片阴影。自旋达到极限时，轮廓可能出现一段直边。对于一般的凸形区域，仅凭水平和竖直跨度无法确定面积。对克尔黑洞，一族圆盘却可以精确描述阴影所占的整个区域。

对质量满足 $M>0$、自旋满足 $|a|\le M$ 的黑洞以及任意观测角度，本文证明了[Feng 和 Lü 的面积比较式 (7.1)](https://arxiv.org/abs/1911.12368)在克尔情形下成立。

$$
\frac{S}{4\pi}\ \le\ \frac{A_{\rm sh}}{27\pi}\ \le\ M^2 .
$$

这里 $S$ 为视界面积的四分之一。证明同时涵盖闭阴影区域和严格捕获区域，包括沿自旋轴观测以及自旋达到极限的情形。任一侧取等号都要求自旋为零。光学计算假定光照只来自所选外部区域的过去零无穷远处，未对望远镜图像的亮度建模。

## 圆盘几何还给出了哪些结果？

* 以水平轴与边界的两个交点为直径端点，可以确定唯一的最大内切圆盘。以最高点和最低点为直径端点，可以确定唯一的最小外包圆盘，这两点之间的距离也是所有点对中的最大值。两项优化均不限制圆心位置。
* 在沿赤道观测极限自旋黑洞的例子中，取 $M=1$ 且自旋为正，水平两端点的坐标为 −2 和 7。最大内切圆的圆心横坐标为 2.5，半径为 4.5。最小外包圆的圆心横坐标为 2，半径为 $\sqrt{27}$。若把内圆的圆心固定在后一个位置，半径最大只能取 4。
* 固定质量和观测角度，先将负自旋图像左右翻转，使自旋方向一致。再将各图像的横坐标减去对齐后的位移量 $2|a|\sin i$，对图像进行平移。自旋绝对值较大的任一阴影，都是自旋绝对值较小的每个阴影的真子集。无论自旋正负，面积都随自旋绝对值的增加而严格减小。沿赤道观测得到的阴影共用同一对最高点和最低点。
* 已知角尺度 $M/D_{\rm obs}$ 时，最小和最大角宽度可以确定无量纲自旋大小 $|a|/M$。若自旋非零，还可以确定倾角，仅余关于赤道的镜像歧义。已知倾角且视线不沿极轴时，仅凭这两个宽度的比值就足以确定 $|a|/M$。要得到有量纲的 $|a|$，还须知道质量。精确条件下解的唯一性并不保证存在噪声时的估计精度。

### 对假设的两项检验

* **自旋的正负会影响包含关系。** 在赤道上不做镜像翻转，直接按带符号的位移量平移，令 $u=x-2j$，其中 $j=a/M$。点 $(u,y)=(4.99,0)$ 以 $M$ 为单位，在 $a/M=1$ 时位于阴影内，在 $a/M=-1/\sqrt{2}$ 时则位于阴影外。
* **两种情况下的最小和最大角宽度都可能相同。** 假设没有独立测得的角尺度或倾角。考虑以 30 度倾角观测极限自旋黑洞，以及沿赤道观测 $|a|/M$ 约为 0.76819 的黑洞。如果后者的角尺度约为前者的 0.95094 倍，两者的最小和最大角宽度就分别相同。两个阴影都不是圆形。[计算程序](stress/geometry.py)和[推导](stress/README.md#geometry-and-counterexamples)给出了精确构造。

## 与已有结果的关系

[Takahashi](https://arxiv.org/abs/astro-ph/0505316) 给出了沿坐标轴的跨度。[Goodchild](https://doi.org/10.5281/zenodo.23136851) 给出了面积的求积公式和若干特例。利用 [Gralla 和 Lupsasca](https://arxiv.org/pdf/2007.10336#page=8) 的法向量公式，可以简洁地证明两个圆的最优性，详见第 III 节。[Wong 和 Mummery](https://arxiv.org/abs/2611.14625) 讨论了径向方程的选根问题，包括极限自旋下的障碍。

[Macedo 等人](https://arxiv.org/pdf/1308.0018#page=5)和[Zhou 等人](https://arxiv.org/pdf/2611.40812#page=17)展示了面积如何随自旋变化。[Johnson 等人](https://arxiv.org/pdf/1907.04329#page=8)提出可以根据大小和不对称性唯一确定参数，[Keeble 等人](https://arxiv.org/abs/2502.20312)则实现了数值反演。[Tsupko](https://arxiv.org/pdf/1702.04005#page=5) 讨论了赤道观测时的自旋极限及近极限情形的近似。

本文在克尔参数的全部取值范围内证明了面积不等式，并确定了取等号的情形。用圆盘描述整个阴影区域，还能得到精确的包含关系、给定圆心时对所有倾角一致成立的最优界，以及集合和投影宽度之间的严格次序。我们不主张优先权。证明采用无穷远处的真空碰撞参数平面，不能据此推断等离子体的辐射或有限距离处的成像。

<a id="reproduction"></a>

## 复现

若要在 Linux 上检查未经修改的检出副本，请在重新构建前于仓库根目录运行 `sha256sum -c SHA256SUMS`。清单涵盖除清单自身以外的所有受版本控制的文件。重新生成的 PDF 时间戳可能不同。

1. **Lean 4。** 请使用指定版本的[工具链](lean/lean-toolchain)和[依赖清单](lean/lake-manifest.json)，在 `lean` 中按[配置和核验命令](lean/VERIFICATION.md#reproduction)操作。主要命题为 [Kerr.shadow_area](lean/Kerr/Main.lean#L139)、[Kerr.capture_area](lean/Kerr/Main.lean#L144)、[Kerr.equality_iff](lean/Kerr/Conclusions.lean#L31)、[Kerr.physical_boundary](lean/Kerr/Conclusions.lean#L41)、[Kerr.optimal_area](lean/Kerr/OptimalArea.lean#L68)、[Kerr.shadow_area_strict_spin](lean/Kerr/Spin.lean#L123) 和 [Kerr.inverse_known_scale](lean/Kerr/Inverse.lean#L72)。
2. **符号与数值测试。** 请使用 SymPy 1.14.0 和 mpmath 1.3.0，在本目录运行 `python -B verify.py`。脚本会在一个空的临时目录中准备九个程序。参考运行使用了 x64 平台上的 CPython 3.13.17。数值对照通过断言检查，并将输出与保存的快照比较。浮点诊断结果可能受平台和库版本影响。[数值说明](stress/README.md)、[包围区间](stress/polygon.csv)、[数值求积](stress/orbits.csv)、[最优圆](stress/optimal.csv)、[支撑函数检查](stress/support.csv)和[数值敏感性示例](stress/conditioning.csv)中包括轴向观测和极限自旋测试。
3. **结果解读。** 论文第 II 节和第 V 节给出了物理延拓和优化问题的书面论证。[捕获说明](capture/Capture.md)给出了估计面积的另一种方法。[支撑函数检查](stress/support-audit.md)记录了精度损失。[核验索引](lean/VERIFICATION.md)区分了 Lean 已证明的蕴含关系、解析推导步骤和观测假设。

形式化证明从物理模型的径向四次多项式出发。[核验索引](lean/VERIFICATION.md#limits-of-the-verification)标明了构造和延拓测地线时哪些步骤依赖书面论证。第 V B 节和第 V C 节中，固定自旋后对倾角进行优化的论证，以及无需角尺度的比值证明，也均为书面证明。[构建日志](evidence/lean.log)包含按顺序检查各模块的记录，以及连同导入模块重新进行内核重放的记录。

## 许可与署名

根据[许可声明](LICENSE.md)，原创软件和 Lean 源文件采用 MIT 许可，原创文字、插图及说明材料采用 CC BY 4.0。第三方源码和依赖项保留各自的条款。引用时请注明 *Disk geometry and area bounds for Kerr black hole shadows*、版本 v1.0.0 或确切的提交标识，以及[对应版本的仓库](https://github.com/Myles-Physics-Research/kerr-shadow-geometry/tree/v1.0.0)。

存档包含原创研究文件和本地核验证据，不包含第三方论文 PDF、工具链或依赖缓存。源文件、代码和文字均在 AI 辅助下完成。这不表示论文已获期刊接收或经过外部同行评审。参见[权利与署名](LICENSE.md)。
