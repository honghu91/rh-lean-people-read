"use strict";

const site = (() => {
  const script = document.currentScript;
  const base = new URL("./", script.src);
  const isStatic = script.dataset.mode === "static";
  const directoryPages = new Set(["/lean", "/proof/grh", "/proof/notes", "/proof/index"]);
  const jsonFiles = new Map();
  let searchIndex;

  function href(link) {
    if (!isStatic || !link.startsWith("/") || link.startsWith("//")) return link;
    const url = new URL(link, base);
    let pathname = url.pathname;
    if (pathname === "/" && url.searchParams.has("file")) pathname = "/lean";
    if (directoryPages.has(pathname)) pathname += "/";
    return base.pathname + pathname.slice(1) + url.search + url.hash;
  }

  function isPage(page) {
    const pathname = href(page);
    return location.pathname === pathname || (isStatic && location.pathname === pathname + "index.html");
  }

  function rebaseLinks(content) {
    if (!isStatic) return;
    for (const anchor of content.querySelectorAll('a[href^="/"]')) {
      anchor.setAttribute("href", href(anchor.getAttribute("href")));
    }
  }

  function modulePath(file) {
    const segments = file?.split("/");
    if (!file?.endsWith(".lean") || segments.some(part => !part || part === "." || part === ".." || part.includes("\\"))) {
      throw new Error("找不到这个 Lean 文件。");
    }
    return segments.map(encodeURIComponent).join("/");
  }

  function staticJson(filename, message = "无法读取站点数据。请刷新页面重试。") {
    if (!jsonFiles.has(filename)) {
      const request = fetch(new URL(filename, base)).then(response => {
        if (!response.ok) throw new Error(message);
        return response.json();
      }).catch(error => {
        jsonFiles.delete(filename);
        throw error;
      });
      jsonFiles.set(filename, request);
    }
    return jsonFiles.get(filename);
  }

  async function staticApi(endpoint, params) {
    switch (endpoint) {
      case "project": return staticJson("data/project.json");
      case "search": {
        const nodes = await staticJson("data/search.json");
        searchIndex ??= projectQueries.buildSearchIndex(nodes);
        return projectQueries.search(searchIndex, (params.get("q") ?? "").slice(0, 200));
      }
      case "proofs": {
        const filters = projectQueries.proofParameters(params);
        if (!filters) throw new Error("证明清单参数无效。");
        return projectQueries.listProofs(await staticJson("data/proofs.json"), filters);
      }
      case "document": {
        const file = modulePath(params.get("file"));
        return staticJson("data/documents/" + file + ".json", "找不到这个 Lean 文件。");
      }
      case "explain": {
        const line = params.get("line");
        if (!/^[1-9]\d*$/.test(line ?? "")) throw new Error("请选择要查看的声明。");
        const file = modulePath(params.get("file"));
        const guides = await staticJson("data/explanations/" + file + ".json", "找不到这个声明。");
        if (!guides[line]) throw new Error("找不到这个声明。");
        return guides[line];
      }
      case "tree": {
        const line = params.get("line");
        const direction = params.get("direction") ?? "outgoing";
        if ((line !== null && !/^[1-9]\d*$/.test(line)) || !["outgoing", "incoming"].includes(direction)) {
          throw new Error("引用树参数无效。");
        }
        const file = modulePath(params.get("file"));
        const trees = await staticJson("data/references/" + file + ".json", "找不到这个引用节点。");
        const tree = trees[line ?? "file"]?.[direction];
        if (!tree) throw new Error("找不到这个引用节点。");
        return tree;
      }
      default: throw new Error("找不到这个页面。");
    }
  }

  async function api(endpoint, params) {
    const search = new URLSearchParams(params);
    if (isStatic) return staticApi(endpoint, search);
    const response = await fetch("/api/" + endpoint + (search.size ? "?" + search : ""));
    const data = await response.json();
    if (!response.ok) throw new Error(data.error ?? "请求失败，请重试。");
    return data;
  }

  function readProof(file) {
    if (file === null) return fetch(href("/proof/grh.md"));
    if (!isStatic) return fetch("/proof/module.md?" + new URLSearchParams({ file }));
    const markdownFile = modulePath(file).replace(/\.lean$/, ".md");
    return fetch(new URL("proof/modules/" + markdownFile, base));
  }

  function readProgress() {
    if (isStatic) return fetch(new URL("data/progress.json", base), { cache: "no-cache" });
    return fetch("/api/proof-progress", { cache: "no-store" });
  }

  return { isStatic, href, isPage, rebaseLinks, api, readProof, readProgress };
})();
