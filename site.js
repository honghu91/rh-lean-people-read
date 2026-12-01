"use strict";

const site = (() => {
  const script = document.currentScript;
  const base = new URL("./", script.src);
  const isStatic = script.dataset.mode === "static";
  const directoryPages = new Set(["/lean", "/proof/grh", "/proof/notes", "/proof/index"]);
  const jsonFiles = new Map();
  const preferenceKey = "grh-language:" + base.pathname;
  const requestedLanguage = new URLSearchParams(location.search).get("lang");
  let savedLanguage;
  try {
    savedLanguage = localStorage.getItem(preferenceKey);
  } catch {
    // Language can still be selected through the page URL.
  }
  const language = requestedLanguage === "en" || requestedLanguage === "zh"
    ? requestedLanguage
    : savedLanguage === "en" ? "en" : "zh";
  const { t, locale, localize } = i18n.create(language);
  let searchIndex;

  function addLanguage(params) {
    if (language === "en" || requestedLanguage === "zh") params.set("lang", language);
    return params;
  }

  function href(link) {
    if (!link.startsWith("/") || link.startsWith("//")) return link;
    const url = new URL(link, base);
    let pathname = url.pathname;
    if (isStatic && pathname === "/" && url.searchParams.has("file")) pathname = "/lean";
    if (pathname === "/" || directoryPages.has(pathname)) addLanguage(url.searchParams);
    if (isStatic && directoryPages.has(pathname)) pathname += "/";
    return (isStatic ? base.pathname + pathname.slice(1) : pathname) + url.search + url.hash;
  }

  function isPage(page) {
    const pathname = new URL(href(page), base).pathname;
    return location.pathname === pathname || (isStatic && location.pathname === pathname + "index.html");
  }

  function rebaseLinks(content) {
    for (const anchor of content.querySelectorAll('a[href^="/"]')) {
      anchor.setAttribute("href", href(anchor.getAttribute("href")));
    }
  }

  function modulePath(file) {
    const segments = file?.split("/");
    if (!file?.endsWith(".lean") || segments.some(part => !part || part === "." || part === ".." || part.includes("\\"))) {
      throw new Error(t("找不到这个 Lean 文件。"));
    }
    return segments.map(encodeURIComponent).join("/");
  }

  function staticJson(filename, message = "无法读取站点数据。请刷新页面重试。") {
    if (!jsonFiles.has(filename)) {
      const request = fetch(new URL(filename, base)).then(response => {
        if (!response.ok) throw new Error(t(message));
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
        if (!filters) throw new Error(t("证明清单参数无效。"));
        return projectQueries.listProofs(await staticJson("data/proofs.json"), filters);
      }
      case "document": {
        const file = modulePath(params.get("file"));
        return staticJson("data/documents/" + file + ".json", "找不到这个 Lean 文件。");
      }
      case "explain": {
        const line = params.get("line");
        if (!/^[1-9]\d*$/.test(line ?? "")) throw new Error(t("请选择要查看的声明。"));
        const file = modulePath(params.get("file"));
        const guides = await staticJson("data/explanations/" + file + ".json", "找不到这个声明。");
        if (!guides[line]) throw new Error(t("找不到这个声明。"));
        return guides[line];
      }
      case "tree": {
        const line = params.get("line");
        const direction = params.get("direction") ?? "outgoing";
        if ((line !== null && !/^[1-9]\d*$/.test(line)) || !["outgoing", "incoming"].includes(direction)) {
          throw new Error(t("引用树参数无效。"));
        }
        const file = modulePath(params.get("file"));
        const trees = await staticJson("data/references/" + file + ".json", "找不到这个引用节点。");
        const tree = trees[line ?? "file"]?.[direction];
        if (!tree) throw new Error(t("找不到这个引用节点。"));
        return tree;
      }
      default: throw new Error(t("找不到这个页面。"));
    }
  }

  async function serverApi(endpoint, search) {
    const response = await fetch("/api/" + endpoint + (search.size ? "?" + search : ""));
    const data = await response.json();
    if (!response.ok) throw new Error(t(data.error ?? "请求失败，请重试。"));
    return data;
  }

  function englishFile(filename) {
    return fetch(new URL("locales/en/" + filename, base));
  }

  function withEnglishProse(value, translations) {
    if (typeof value === "string") return Object.hasOwn(translations, value) ? translations[value] : value;
    if (Array.isArray(value)) return value.map(item => withEnglishProse(item, translations));
    if (value && typeof value === "object") {
      return Object.fromEntries(Object.entries(value).map(([key, item]) => [key, withEnglishProse(item, translations)]));
    }
    return value;
  }

  async function api(endpoint, params) {
    const search = new URLSearchParams(params);
    const data = await (isStatic ? staticApi(endpoint, search) : serverApi(endpoint, search));
    if (language !== "en") return data;
    if (endpoint === "document" && data.markdown) {
      const file = modulePath(search.get("file")).replace(/\.lean$/, ".md");
      const response = await englishFile("lean/" + file);
      if (!response.ok) throw new Error(t("英文版暂未发布。"));
      return { ...data, markdown: await response.text() };
    }
    if (endpoint === "explain") {
      const translations = await staticJson("locales/en/guides.json", "英文版暂未发布。");
      return withEnglishProse(data, translations);
    }
    return data;
  }

  function readProof(file, edition = language) {
    if (edition === "en") {
      const name = file === null ? "grh.md" : "modules/" + modulePath(file).replace(/\.lean$/, ".md");
      return englishFile("proof/" + name);
    }
    if (file === null) return fetch(href("/proof/grh.md"));
    if (!isStatic) return fetch("/proof/module.md?" + new URLSearchParams({ file }));
    const markdownFile = modulePath(file).replace(/\.lean$/, ".md");
    return fetch(new URL("proof/modules/" + markdownFile, base));
  }

  function readProgress() {
    if (isStatic) return fetch(new URL("data/progress.json", base), { cache: "no-cache" });
    return fetch("/api/proof-progress", { cache: "no-store" });
  }

  localize(document);
  const languageControl = document.getElementById("site-language");
  languageControl.value = language;
  if (requestedLanguage === language) {
    try {
      localStorage.setItem(preferenceKey, language);
    } catch {
      // The URL continues to carry the requested language.
    }
  }
  languageControl.addEventListener("change", () => {
    const url = new URL(location.href);
    url.searchParams.set("lang", languageControl.value);
    location.assign(url);
  });
  for (const link of document.querySelectorAll('.header-actions a[href]:not([href^="#"]), .brand[href], .proof-index-link')) {
    const url = new URL(link.getAttribute("href"), location.href);
    addLanguage(url.searchParams);
    link.setAttribute("href", url.pathname + url.search + url.hash);
  }

  return { language, locale, t, isStatic, href, isPage, addLanguage, rebaseLinks, api, readProof, readProgress };
})();
