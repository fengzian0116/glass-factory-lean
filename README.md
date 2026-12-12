# 用纯数学破解《流光玻璃厂》｜怎样在五分钟内逃出车间？

[中文论文 PDF](output/pdf/Glass-Factory.pdf) · [English paper PDF](output/pdf/Glass-Factory-EN.pdf) · [LaTeX 源码](paper/) · [生路证明](Escape.lean)

**先找出口，别把希望全押在标签上。** 我们用 Lean 4 证明怎样在五分钟内走出异常车间。能否继续逃出整座工厂，原作没有提供足够的条件。

## 五分钟内怎么走出车间

主管失联，眼前的车间也跟记忆对不上。按 W9 处理非橙红签，遇到蓝签按尾页 T2 的例外保留。**把可能有出口的地方分区，按固定顺序逐区查找。认出真正的出口就立即通过。** 如果可能漏看一次，第一轮没有找到就再走一轮。

这条路线要求真出口固定、能够安全通过，检查过程本身安全，而且不会把假出口认成真的。将五分钟内能完成的检查数记为 `t`，包括移动和穿过出口所需的时间。若有 `n` 个候选区，整个搜索最多漏认 `e` 次，Lean 证明能保证走出车间的充要条件为

$$n(e+1) \leq t.$$

例如，五分钟能完成五次检查时，五个区且不漏看，一轮即可。若只有三个区却可能漏看一次，五次仍然不够。无论怎样安排，总有一个区最多只检查了一次。真出口若恰在那里，唯一的机会就可能被错过。六次允许检查两轮，足以保证走出车间。

[搜索证明](Escape.lean)中的 `Glass.Search.sweep_wins` 给出具体策略，`escape_iff` 证明其最坏检查次数已最优，`five_probes_fail` 给出反例。分区数、检查速度和漏认上限是分析参数。这里证明的是走出异常车间，离开整座工厂和贴签等到天亮能否获救仍取决于其他机制。

## 找不到出口时，为什么一百万张标签也不够

车间员工先看到标志褪色，遵照 W8 弃尽橙红签。随后主管失联，车间看起来也不对。搜索五分钟后依然找不到出口，W9 又要求用剩余的橙红签。

如果贴签至少要有一张，且弃签不可撤销、现场没有补给，**这个分支对任意初始库存都不可行**。把库存从两张提高到一百万张，得到的结果完全相同。Lean 证明见 [`Glass.no_stock_suffices`](Model.lean)。

该结论采用 W8、W9 依次触发的解释。若异常一开始就转入 W9，跳过弃签，或者允许零张也算完成动作，反例就不再适用。在先弃尽、无补给且贴签须非空的解释下，保证合规就必须在限时内脱困，见 `unmodified_route`。缺签本身不能推出死亡。

## 怎样让后备方案可执行

设 `h` 为允许保留的上限，`B` 为后续补给的保证下限，`K` 为应急用签的最大需求。初始库存允许取任意不小于二的数。要对所有这些情形和两种搜索结果都可行，充要条件为

$$K \leq \min(2,h)+B.$$

| 允许保留 | 保证补给 | 后续最多需用 | 能否统一保障 |
| ---: | ---: | ---: | :--- |
| 0 | 0 | 1 | 不能 |
| 1 | 0 | 1 | 能 |
| 0 | 1 | 1 | 能 |
| 10 | 0 | 3 | 不能，起点可能只有两张 |

无补给且应急动作至少用一张、只要求能完成这一次贴签时，最小的修订是允许留一张。这是论文提出的规则修订。原作未授予这一例外。

## 如何核对

- [原作底本](https://rule-wiki.wikidot.com/flowlight-glass-factory)采用 B 站三庭抗礼《流光玻璃厂规则怪谈》，档案馆第 4 版。本文选取车间员工规范第七版的第 5、6、8、9 条及尾页第 2 条，依照 [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/) 重新表述与分析。
- [`Model.lean`](Model.lean) 中的 `exact_need` 逆向计算任意有限事件串的最低可行库存，`greedy_iff` 证明每次保留允许的最大数量，无须知道后续事件。两者都对所有有限串成立。
- `least_exception` 和 `robust_iff` 分别给出单条轨迹和整组轨迹的修订界。另见 `continuous_floor` 对库存检查时点的分析，以及 `blue_conflict`、`unique_exception` 对蓝签例外的分析。
- 自定义实验可运行 `lake exe audit 3 2 1 3`，四个参数依次为初始库存、保留上限、补给量和需求量。输出分别判断这条具体轨迹，以及以补给量为下限、需求量为上限的整组轨迹。

## 复现 Lean 4 证明

安装 Lean 和 Lake 后，在项目根目录执行以下命令。仓库锁定 Lean 4.36.0，只需标准库。

```sh
lake build
lake exe audit
lake env lean Check.lean
```

[Model.lean](Model.lean) 定义和验证规则，[Escape.lean](Escape.lean) 检验生路与失败情形。构建时会核验两个文件。演示程序输出部分算例，最后一条命令列出 28 个定理的公理依赖。

### 用 LaTeX 编译中英文论文

在根目录用 [Tectonic](https://tectonic-typesetting.github.io/) 编译。首次运行会下载所需的宏包和 Fandol 中文字体。两篇论文分别从 [中文正文](paper/body.tex) 和 [英文正文](paper/english.tex) 读取内容。

```sh
tectonic --outdir output/pdf paper/Glass-Factory.tex
tectonic --outdir output/pdf paper/Glass-Factory-EN.tex
```

## 用纯数学破解规则怪谈

| 项目 | 要找的生路 |
| --- | --- |
| [动物园规则怪谈](https://github.com/fengzian0116/zoo-rules-lean) | 怎样才能活着出园？ |
| [妈妈留的纸条](https://github.com/fengzian0116/mothers-note-lean) | 怎样独自在家活过三十天？ |
| [大洛山登山健身步道](https://github.com/fengzian0116/luo-mountain-lean) | 第 61 分钟，该不该越过黄线？ |
| [流光玻璃厂规则怪谈](https://github.com/fengzian0116/glass-factory-lean) | 怎样在五分钟内逃出车间？ |
| [电梯生存须知](https://github.com/fengzian0116/elevator-rules-lean) | 按下哪一层，才能活着回到地面？ |
| [雪山小屋](https://github.com/fengzian0116/snow-cabin-lean) | 守在炉火旁，能活到救援来吗？ |

选篇参考[规则怪谈档案馆高分页面](https://rule-wiki.wikidot.com/highest-rated-pages)。六篇论文均为独立研究稿，研究与写作由 Codex 辅助。
