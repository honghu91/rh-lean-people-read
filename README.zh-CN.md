# 广义黎曼猜想的证明笔记

[English](README.md)

本项目以中英文自然语言整理 `New.grh` 及其关于狄利克雷 L 函数和黎曼 ζ 函数的推论。笔记按 `grh-compact` 的数学论证顺序编排，该精简版由 Claude 根据 Levent Alpöge 的 Lean 4 证明改写。文中引用链接可查阅所用的引理和定义，也可通过单独标注的 Lean 源码链接核对相应行。

笔记由 Bin.Wang 整理。自然语言证明尚未经人工审核，仅供参考。

## 在线阅读

首次访问默认显示英文。可在页面右上角切换中文，网站会在同一浏览器中记住语言选择，切换时也会保留当前证明小节。

- 按数学论证顺序阅读。 [证明全文](https://honghu91.github.io/rh-lean-people-read/)
- 直接打开中文版。 [中文证明](https://honghu91.github.io/rh-lean-people-read/?lang=zh)
- 按名称或文件查找声明，并查看笔记的覆盖进度。 [证明清单](https://honghu91.github.io/rh-lean-people-read/proof/index/?lang=zh)
- 浏览声明之间的引用并核对形式化源码。 [Lean 引用浏览器](https://honghu91.github.io/rh-lean-people-read/lean/?lang=zh)

## 本地预览

本仓库包含发布到 GitHub Pages 的静态文件。浏览器会在阅读、搜索和查看引用时按需加载 Markdown 和 JSON。使用 Python 3 即可预览，在仓库根目录运行以下命令。

```sh
python3 -m http.server 8000 --bind 127.0.0.1
```

在浏览器中打开本地预览。 [http://127.0.0.1:8000/](http://127.0.0.1:8000/)

## 仓库结构

| 路径 | 内容 |
| --- | --- |
| `proof/` | 中文证明全文、分模块笔记，以及证明阅读器和清单页面 |
| `locales/en/` | 英文证明笔记、声明说明和导读 |
| `lean/` | Lean 引用浏览器 |
| `data/` | 源码与声明数据、搜索索引、引用关系及进度 |

## 来源与致谢

笔记对应 `grh-compact` 的 `72fead102f663d5c7a407964a13dc0cf9d977207` 版本。原证明由 Levent Alpöge 与 Claude 完成。 [Levent Alpöge 关于证明的说明](https://alpo.ge/remark.pdf)

许可与署名详见仓库所附文件。 [许可证](LICENSE) · [版权声明](NOTICE) · [Mathlib 署名](ATTRIBUTION.md)
