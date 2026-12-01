// Axe-equivalent WCAG 2.1 AA and WAI-ARIA 1.2 accessibility audit for Playwright pages.
// Checks document metadata, landmarks, duplicate IDs, ARIA roles/attributes/targets,
// accessible names, WCAG 2.5.3 label-in-name, aria-hidden focus containment, keyboard
// scrollability, and composited sRGB text color contrast.
import type { Page } from "@playwright/test";

export interface A11yViolation {
  readonly rule: string;
  readonly target: string;
  readonly detail: string;
}

export const scanAccessibility = (page: Page): Promise<ReadonlyArray<A11yViolation>> =>
  page.evaluate(() => {
    const violations: Array<{ rule: string; target: string; detail: string }> = [];

    const VALID_ROLES = new Set([
      "alert",
      "alertdialog",
      "application",
      "article",
      "banner",
      "button",
      "cell",
      "checkbox",
      "columnheader",
      "combobox",
      "complementary",
      "contentinfo",
      "definition",
      "dialog",
      "directory",
      "document",
      "feed",
      "figure",
      "form",
      "grid",
      "gridcell",
      "group",
      "heading",
      "img",
      "link",
      "list",
      "listbox",
      "listitem",
      "log",
      "main",
      "marquee",
      "math",
      "menu",
      "menubar",
      "menuitem",
      "menuitemcheckbox",
      "menuitemradio",
      "meter",
      "navigation",
      "none",
      "note",
      "option",
      "presentation",
      "progressbar",
      "radio",
      "radiogroup",
      "region",
      "row",
      "rowgroup",
      "rowheader",
      "scrollbar",
      "search",
      "searchbox",
      "separator",
      "slider",
      "spinbutton",
      "status",
      "switch",
      "tab",
      "table",
      "tablist",
      "tabpanel",
      "term",
      "textbox",
      "timer",
      "toolbar",
      "tooltip",
      "tree",
      "treegrid",
      "treeitem",
    ]);

    const describe = (el: Element): string => {
      const tag = el.tagName.toLowerCase();
      const id = el.id ? `#${el.id}` : "";
      const cls =
        typeof el.className === "string" && el.className.trim().length > 0
          ? `.${el.className.trim().split(/\s+/).slice(0, 3).join(".")}`
          : "";
      return `${tag}${id}${cls}`;
    };

    const isRendered = (el: Element): boolean => {
      let cur: Element | null = el;
      while (cur !== null) {
        if (cur instanceof HTMLElement && cur.hidden) return false;
        const style = getComputedStyle(cur);
        if (style.display === "none" || style.visibility === "hidden") return false;
        cur = cur.parentElement;
      }
      return true;
    };

    const isAriaHidden = (el: Element): boolean => el.closest('[aria-hidden="true"]') !== null;

    const isVisuallyClipped = (el: Element): boolean => {
      let cur: Element | null = el;
      while (cur !== null) {
        const rect = cur.getBoundingClientRect();
        const style = getComputedStyle(cur);
        if (rect.width <= 2 && rect.height <= 2 && style.overflow === "hidden") return true;
        cur = cur.parentElement;
      }
      return false;
    };

    const isDisabled = (el: Element): boolean =>
      el.closest(":disabled, [aria-disabled='true']") !== null;

    const visibleText = (el: Element): string => {
      let out = "";
      for (const child of el.childNodes) {
        if (child.nodeType === Node.TEXT_NODE) {
          out += child.textContent ?? "";
        } else if (child instanceof Element) {
          if (child.getAttribute("aria-hidden") === "true") continue;
          const style = getComputedStyle(child);
          if (style.display === "none" || style.visibility === "hidden") continue;
          out += visibleText(child);
        }
      }
      return out.replace(/\s+/g, " ").trim();
    };

    const accessibleName = (el: Element): string => {
      const labelledBy = el.getAttribute("aria-labelledby");
      if (labelledBy !== null && labelledBy.trim().length > 0) {
        const joined = labelledBy
          .trim()
          .split(/\s+/)
          .map((id) => document.getElementById(id)?.textContent?.trim() ?? "")
          .filter(Boolean)
          .join(" ");
        if (joined.length > 0) return joined;
      }
      const ariaLabel = el.getAttribute("aria-label");
      if (ariaLabel !== null && ariaLabel.trim().length > 0) return ariaLabel.trim();
      if (
        el instanceof HTMLInputElement ||
        el instanceof HTMLTextAreaElement ||
        el instanceof HTMLSelectElement
      ) {
        if (el.labels && el.labels.length > 0) {
          const fromLabels = Array.from(el.labels)
            .map((l) => visibleText(l))
            .filter(Boolean)
            .join(" ");
          if (fromLabels.length > 0) return fromLabels;
        }
      }
      const text = visibleText(el);
      if (text.length > 0) return text;
      const title = el.getAttribute("title");
      if (title !== null && title.trim().length > 0) return title.trim();
      return "";
    };

    // 1. Document title, html[lang], main landmark, and h1.
    if (document.title.trim().length === 0) {
      violations.push({ rule: "document-title", target: "document", detail: "Missing <title>" });
    }
    const lang = document.documentElement.getAttribute("lang") ?? "";
    if (!/^[a-z]{2,3}(?:-[A-Za-z0-9]+)*$/.test(lang)) {
      violations.push({
        rule: "html-has-lang",
        target: "html",
        detail: `Invalid or missing lang="${lang}"`,
      });
    }
    const mains = Array.from(document.querySelectorAll("main, [role='main']")).filter(
      (el) => isRendered(el) && !isAriaHidden(el),
    );
    if (mains.length !== 1) {
      violations.push({
        rule: "landmark-one-main",
        target: "main",
        detail: `Expected 1 main landmark, found ${mains.length}`,
      });
    }
    const h1s = Array.from(document.querySelectorAll("h1, [role='heading'][aria-level='1']")).filter(
      (el) => isRendered(el) && !isAriaHidden(el),
    );
    if (h1s.length === 0) {
      violations.push({
        rule: "page-has-heading-one",
        target: "main",
        detail: "Page must contain at least one level-1 heading",
      });
    }

    // 2. Unique IDs across the document.
    const seenIds = new Map<string, Element>();
    for (const el of document.querySelectorAll("[id]")) {
      const id = el.id;
      if (id.length === 0) continue;
      if (seenIds.has(id)) {
        violations.push({
          rule: "duplicate-id",
          target: describe(el),
          detail: `Duplicate id="${id}"`,
        });
      } else {
        seenIds.set(id, el);
      }
    }

    // 3. ARIA roles, boolean/tristate values, ID references, and tabindex.
    for (const el of document.querySelectorAll("*")) {
      const role = el.getAttribute("role");
      if (role !== null && !VALID_ROLES.has(role)) {
        violations.push({
          rule: "aria-roles",
          target: describe(el),
          detail: `Unknown ARIA role="${role}"`,
        });
      }
      if (el instanceof HTMLElement && el.tabIndex > 0) {
        violations.push({
          rule: "tabindex",
          target: describe(el),
          detail: `Positive tabindex=${el.tabIndex}`,
        });
      }
      if (!isRendered(el) || isAriaHidden(el)) continue;

      for (const attr of ["aria-expanded", "aria-selected", "aria-invalid"]) {
        const val = el.getAttribute(attr);
        if (val !== null && val !== "true" && val !== "false") {
          violations.push({
            rule: "aria-valid-attr-value",
            target: describe(el),
            detail: `Invalid ${attr}="${val}"`,
          });
        }
      }
      const pressed = el.getAttribute("aria-pressed");
      if (pressed !== null && pressed !== "true" && pressed !== "false" && pressed !== "mixed") {
        violations.push({
          rule: "aria-valid-attr-value",
          target: describe(el),
          detail: `Invalid aria-pressed="${pressed}"`,
        });
      }
      for (const refAttr of ["aria-labelledby", "aria-describedby", "aria-controls"]) {
        const raw = el.getAttribute(refAttr);
        if (raw === null || raw.trim().length === 0) continue;
        for (const id of raw.trim().split(/\s+/)) {
          if (document.getElementById(id) === null) {
            violations.push({
              rule: "aria-valid-attr-value",
              target: describe(el),
              detail: `${refAttr} references missing id="${id}"`,
            });
          }
        }
      }
    }

    // 4. aria-hidden="true" must never expose focusable descendants.
    for (const hiddenRoot of document.querySelectorAll('[aria-hidden="true"]')) {
      const candidates = [
        hiddenRoot,
        ...hiddenRoot.querySelectorAll(
          "a[href], button, input, textarea, select, [tabindex], [contenteditable='true']",
        ),
      ];
      for (const item of candidates) {
        if (!(item instanceof HTMLElement) || !isRendered(item)) continue;
        if (item instanceof HTMLButtonElement && item.disabled) continue;
        if (item instanceof HTMLInputElement && item.disabled) continue;
        if (item instanceof HTMLTextAreaElement && item.disabled) continue;
        if (item.tabIndex >= 0) {
          violations.push({
            rule: "aria-hidden-focus",
            target: describe(item),
            detail: "Focusable element inside aria-hidden='true'",
          });
        }
      }
    }

    // 5. Accessible names and WCAG 2.5.3 label-content-name-mismatch on controls and named regions.
    const controlSelector = [
      "button",
      "a[href]",
      "input:not([type='hidden'])",
      "textarea",
      "select",
      "[role='button']",
      "[role='textbox']",
      "[role='region']",
      "[role='group']",
      "[role='log']",
    ].join(", ");

    for (const el of document.querySelectorAll(controlSelector)) {
      if (!isRendered(el) || isAriaHidden(el)) continue;
      const name = accessibleName(el);
      // Bare geometric triangles/arrows without a real word do not count as accessible labels.
      const meaningful = /[\p{L}\p{N}]/u.test(name);
      if (name.length === 0 || !meaningful) {
        violations.push({
          rule: "accessible-name",
          target: describe(el),
          detail: `Control has empty or non-descriptive accessible name (${JSON.stringify(name)})`,
        });
        continue;
      }

      if (el.closest("#flick-repl") !== null && el.matches("button, a[href], [role='button']")) {
        const ariaLabel = el.getAttribute("aria-label");
        const shown = visibleText(el);
        if (ariaLabel !== null && /[\p{L}\p{N}]/u.test(shown)) {
          const normLabel = ariaLabel.replace(/\s+/g, " ").trim().toLowerCase();
          const normShown = shown.replace(/\s+/g, " ").trim().toLowerCase();
          if (!normLabel.includes(normShown)) {
            violations.push({
              rule: "label-content-name-mismatch",
              target: describe(el),
              detail: `aria-label ${JSON.stringify(ariaLabel)} does not contain visible text ${JSON.stringify(shown)}`,
            });
          }
        }
      }
    }

    // 6. Scrollable regions must be keyboard-accessible.
    for (const el of document.querySelectorAll("main *")) {
      if (!(el instanceof HTMLElement) || !isRendered(el) || isAriaHidden(el)) continue;
      const style = getComputedStyle(el);
      const scrollsY =
        (style.overflowY === "auto" || style.overflowY === "scroll") &&
        el.scrollHeight > el.clientHeight + 4;
      if (!scrollsY) continue;
      const selfFocusable = el.tabIndex >= 0;
      const hasFocusableChild =
        el.querySelector(
          "a[href], button:not(:disabled), input:not(:disabled), textarea:not(:disabled), [tabindex='0'], [contenteditable='true']",
        ) !== null;
      if (!selfFocusable && !hasFocusableChild) {
        violations.push({
          rule: "scrollable-region-focusable",
          target: describe(el),
          detail: "Scrollable region is not keyboard focusable",
        });
      }
    }

    // 7. WCAG 2.1 AA 1.4.3 color contrast across visible text in header and main.
    const canvas = document.createElement("canvas");
    canvas.width = 1;
    canvas.height = 1;
    const ctx = canvas.getContext("2d", { willReadFrequently: true });
    if (ctx !== null) {
      const parseRgba = (cssColor: string): readonly [number, number, number, number] => {
        ctx.clearRect(0, 0, 1, 1);
        ctx.fillStyle = cssColor;
        ctx.fillRect(0, 0, 1, 1);
        const data = ctx.getImageData(0, 0, 1, 1).data;
        return [data[0] ?? 0, data[1] ?? 0, data[2] ?? 0, (data[3] ?? 0) / 255];
      };

      const blend = (
        fg: readonly [number, number, number, number],
        bg: readonly [number, number, number, number],
      ): readonly [number, number, number, number] => {
        const a = fg[3] + bg[3] * (1 - fg[3]);
        if (a === 0) return [255, 255, 255, 0];
        return [
          (fg[0] * fg[3] + bg[0] * bg[3] * (1 - fg[3])) / a,
          (fg[1] * fg[3] + bg[1] * bg[3] * (1 - fg[3])) / a,
          (fg[2] * fg[3] + bg[2] * bg[3] * (1 - fg[3])) / a,
          a,
        ];
      };

      const effectiveBackground = (el: Element): readonly [number, number, number, number] => {
        const chain: Array<readonly [number, number, number, number]> = [];
        let cur: Element | null = el;
        while (cur !== null) {
          const rgba = parseRgba(getComputedStyle(cur).backgroundColor);
          if (rgba[3] > 0) chain.push(rgba);
          if (rgba[3] >= 0.999) break;
          cur = cur.parentElement;
        }
        let acc: readonly [number, number, number, number] =
          document.documentElement.dataset.theme === "dark" ? [11, 18, 48, 1] : [240, 242, 244, 1];
        for (let i = chain.length - 1; i >= 0; i--) {
          const layer = chain[i];
          if (layer !== undefined) acc = blend(layer, acc);
        }
        return acc;
      };

      const luminance = (rgb: readonly [number, number, number, number]): number => {
        const chan = (v: number): number => {
          const s = v / 255;
          return s <= 0.04045 ? s / 12.92 : ((s + 0.055) / 1.055) ** 2.4;
        };
        return 0.2126 * chan(rgb[0]) + 0.7152 * chan(rgb[1]) + 0.0722 * chan(rgb[2]);
      };

      const ratio = (
        a: readonly [number, number, number, number],
        b: readonly [number, number, number, number],
      ): number => {
        const la = luminance(a);
        const lb = luminance(b);
        return (Math.max(la, lb) + 0.05) / (Math.min(la, lb) + 0.05);
      };

      const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
      const checked = new Set<Element>();
      for (let node = walker.nextNode(); node !== null; node = walker.nextNode()) {
        if ((node.textContent ?? "").trim().length === 0) continue;
        const el = node.parentElement;
        if (el === null || checked.has(el)) continue;
        if (!isRendered(el) || isAriaHidden(el) || isVisuallyClipped(el) || isDisabled(el)) continue;
        const style = getComputedStyle(el);
        if (Number.parseFloat(style.opacity) === 0) continue;
        const rect = el.getBoundingClientRect();
        if (rect.width === 0 || rect.height === 0) continue;
        checked.add(el);

        const bg = effectiveBackground(el);
        const fg = blend(parseRgba(style.color), bg);
        const cr = ratio(fg, bg);
        const fontSize = Number.parseFloat(style.fontSize);
        const weight = Number.parseInt(style.fontWeight, 10) || 400;
        const isLarge = fontSize >= 24 || (fontSize >= 18.66 && weight >= 700);
        const threshold = isLarge ? 3.0 : 4.5;
        if (cr + 0.02 < threshold) {
          violations.push({
            rule: "color-contrast",
            target: describe(el),
            detail: `Contrast ${cr.toFixed(2)}:1 < ${threshold}:1 (${JSON.stringify((node.textContent ?? "").trim().slice(0, 32))})`,
          });
        }
      }
    }

    return violations;
  });
