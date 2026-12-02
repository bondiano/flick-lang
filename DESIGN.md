---
name: Flick
description: Route diagrams, quiet reading surfaces, and compact controls for the Flick website.
colors:
  primary: "#5b3fd6"
  violet-night: "#b7a5ff"
  link-day: "#4a30c4"
  link-night: "#c6b8ff"
  violet-wash-day: "#e4dffa"
  violet-wash-night: "#2d2554"
  action-amber: "#ffc20e"
  action-amber-hover: "#ffd34d"
  rail-amber-day: "#c48a00"
  service-cobalt-day: "#1560d4"
  service-cobalt-night: "#5b9dff"
  service-green-day: "#0e8f5a"
  service-green-night: "#35c986"
  failure-coral-day: "#e8455c"
  failure-coral-night: "#ff6b7f"
  error-text-day: "#c8283f"
  error-text-night: "#ff8496"
  success-day: "#0a7a4c"
  success-night: "#3fd08f"
  ink: "#0e1116"
  paper: "#f0f2f4"
  chalk: "#ffffff"
  night: "#0b1230"
  panel-night: "#141c40"
  heading-night: "#f4f6f8"
  text-day: "#1f252d"
  text-night: "#d8dde4"
  muted-day: "#56606c"
  muted-night: "#a3acc4"
  rule-day: "#d3d7dd"
  rule-night: "#2a3560"
typography:
  headline:
    fontFamily: "Overpass, 'Segoe UI', system-ui, sans-serif"
    fontWeight: 800
    lineHeight: 1.08
  title:
    fontFamily: "Overpass, 'Segoe UI', system-ui, sans-serif"
    fontSize: "1.75rem"
    fontWeight: 800
    lineHeight: 1.2
  body:
    fontFamily: "Overpass, 'Segoe UI', system-ui, sans-serif"
    fontSize: "1.0625rem"
    lineHeight: 1.65
  code:
    fontFamily: "'JetBrains Mono', ui-monospace, 'SFMono-Regular', Menlo, monospace"
  navigation:
    fontFamily: "Overpass, 'Segoe UI', system-ui, sans-serif"
    fontSize: "1rem"
    fontWeight: 600
rounded:
  square: "0px"
  control: "4px"
  action: "8px"
  panel: "16px"
spacing:
  action-gap: "0.75rem"
  panel-inset: "1.5rem"
components:
  button-primary:
    backgroundColor: "{colors.ink}"
    textColor: "{colors.chalk}"
    rounded: "{rounded.action}"
    padding: "0.55rem 1.35rem 0.35rem"
  button-primary-dark:
    backgroundColor: "{colors.paper}"
    textColor: "{colors.ink}"
    rounded: "{rounded.action}"
  button-outline:
    backgroundColor: transparent
    textColor: "{colors.ink}"
    rounded: "{rounded.action}"
    padding: "0.55rem 1.35rem 0.35rem"
  button-demo:
    backgroundColor: "{colors.action-amber}"
    textColor: "{colors.ink}"
    rounded: "{rounded.action}"
    padding: "0.65rem 1rem 0.5rem"
  button-run:
    backgroundColor: "{colors.action-amber}"
    textColor: "{colors.ink}"
    rounded: "{rounded.control}"
    padding: "0.5rem 0.75rem 0.25rem"
  search-field:
    backgroundColor: transparent
    textColor: "{colors.ink}"
    rounded: "{rounded.control}"
    padding: "0.7rem 1rem"
  navigation-link:
    textColor: "{colors.ink}"
    typography: "{typography.navigation}"
  chapter-card:
    backgroundColor: "{colors.chalk}"
    rounded: "{rounded.square}"
  error-code:
    backgroundColor: "{colors.error-text-day}"
    textColor: "{colors.chalk}"
    rounded: "{rounded.square}"
---

# Design System: Flick

## Overview

**Creative North Star: "Railway wayfinding"**

Flick uses route diagrams and station signs to show how a program flows. Color gives each line a job, and labels carry the same meaning for readers who distinguish the colors differently. Documentation uses the same visual cues in a quieter reading column.

Rounded rails connect circular terminals and interchanges across the homepage and brand artwork. Standalone landing panels use generous corners. Dense toolbars and the editor retain a compact rhythm.

**Key Characteristics**

- Color-coded routes with text labels
- Pale gray and deep navy reading themes
- Circular stations, rounded landing panels, and compact toolbars

## Colors

### Primary

Violet carries the brand and denotes the result route. Use the stronger link violet for inline links and text accents, and the violet wash for selected controls. The light and dark themes each supply an accent, link, and wash.

### Secondary

Amber marks actions such as running a program. The button fill and hover color stay consistent across themes. The light theme uses a deeper amber for thin rails so they remain visible against the page.

### Tertiary

Cobalt and green distinguish separate services in diagrams. Coral identifies failure routes. Use the error-text role for diagnostic ink and the success role for completion states. Pair each state with a visible label, symbol, or message.

### Neutral

Paper and Night are the page surfaces. Chalk and Panel Night distinguish inset content and editors. Use Ink or Heading Night for headings, Text Day or Text Night for prose, and the muted roles for hints and secondary labels. Hairlines group adjacent surfaces.

The signature sign, primary landing link, and header Install link use the sign colors. Ink holds Chalk text in the light theme, and Paper holds Ink text in the dark theme.

**The Route Color Rule.** Keep violet for results and brand accents, cobalt and green for distinct services, coral for failures, and amber for actions. Attach labels to the route colors.

Runtime tokens and theme mappings live in [custom.css](docs/src/styles/custom.css). The `--sl-color-white` token is the theme's strongest foreground. It resolves to Ink in the light theme.

## Typography

Overpass serves headings, reading text, and controls. JetBrains Mono serves source code, signatures, shortcuts, and aligned values. The site self-hosts Latin and Cyrillic font subsets.

- Page titles use Overpass 800 with a fluid size (`clamp(2.25rem, 4vw, 3rem)`) and a tight line height (1.08). Article section titles use the title token.
- Article text uses the body token with a 1.65 line height. Keep code legible within prose and headings by using the mono face and disabling ligatures.
- Navigation uses the navigation token. Use tabular numerals where progress and indices need to align.

## Layout

The fixed header is 3.75rem tall. Reading pages center a column up to 56rem wide within the main pane. On wider screens the sidebar takes 17.5rem and the table of contents sits alongside the article. The table of contents keeps the sidebar's width and follows the article. Past 106rem the sidebar, article, and contents stay together in a centered frame. Below 72rem the contents move into a top strip, and below 50rem the sidebar gives way to mobile navigation. The root font scales from 16px to 18px.

The landing page keeps the live signature and compiler result together in one panel. The route map runs vertically below 40rem and switches to its wide drawing above that width. The introduction and proof panel share a row from 60rem. The violet return line connects the proof to the rest of the page, where the route can turn between columns from 75rem. The playground lets the source and output panes share a divider.

## Elevation & Depth

Surfaces use tonal separation and hairlines. The inset strokes on action links are outlines. Dialogs get separation from a dimmed backdrop. Violet outlines indicate keyboard focus, with a 3px stroke and 3px offset for general controls. The search field puts focus around its wrapper. Playground controls use a 2px focus outline at a 3px offset.

## Shapes

Use `--flick-radius-action` (8px) for prominent links and buttons, including Install and lesson actions. Use `--flick-radius-control` (4px) for header controls, the search field, and compact playground and REPL buttons. In-page jump links and the route legend use pill ends. Use `--flick-radius-panel` (16px) for standalone signature signs and code samples on the landing page. Reading panels, attached editor panes, and code tabs use square edges. Preserve space around station rings so a route can end or switch lines without clipping.

### Fork mark and wordmark

The mark has three fills split by straight and 45° transparent channels. The silhouette spans units 8 through 92 on a 100-unit canvas. The left shape uses 25-unit outer corners and the right shapes use 28-unit outer corners. The channels stay 10 units wide on their straight stretches. Quadratic curves soften the joins and the tip of the violet wedge.

The horizontal lockup pairs the mark with outlined lowercase Overpass 800 on a 296 × 100 canvas. Use the [light-background wordmark](docs/public/flick-wordmark.svg) or [dark-background wordmark](docs/public/flick-wordmark-dark.svg) through the shared [Brand component](docs/src/components/Brand.astro). Its header width is 118px on desktop and 104px on mobile. Use the [standalone mark](docs/public/flick-logo.svg) for a square placement. The [SVG favicon](docs/public/favicon.svg) follows the system theme and has an [ICO fallback](docs/public/favicon.ico) with 16, 32, and 48px sizes.

The covers use a shallow, horizontal turnout. The violet branch rises at a small interchange and runs parallel to the muted track. Matching dots mark the three ends. The social card uses the same motif and shows the current site address. [Light cover](docs/public/flick-readme.svg) · [Dark cover](docs/public/flick-readme-dark.svg) · [Social card](docs/public/social.png)

## Components

### Buttons and action links

- **Primary link** uses the sign colors and changes to violet on hover. The landing variant is 52px tall on larger screens and at least 44px tall on phones. The header Install link shares the colors and uses a 44px minimum.
- **Outlined link** uses a 3px inset foreground stroke on the landing page. Hover switches the stroke and text to violet. The lesson secondary action uses a 1px border.
- **Amber button** uses amber fill and Ink text. Hover moves to the lighter amber token. The landing demo is at least 44px tall and shows a progress cursor while disabled. Playground Run uses the compact radius, a 2.125rem minimum height on desktop, and reduced opacity while disabled.
- **Compact controls** use transparent or lightly tinted surfaces, with contrast added on hover and a violet tint for selected options. Playground buttons use a little more padding above the label to center the Overpass lettering visually. Shared focus remains visible when navigating by keyboard.

### Search field

A 2px foreground border encloses the icon and text field. Muted ink marks the icon and placeholder. The wrapper receives a violet outline on focus. Search results use a fine separator and a violet link title.

### Navigation

The shared header pairs the wordmark with top-level links and utility controls. A violet underline marks the current section, and violet text marks hover. On docs, playground, and REPL pages a violet hairline under the header fills as the page scrolls. Moving between pages crossfades the page while the header and the documentation sidebar stay in place. At narrow widths the full navigation is available from the menu button. The documentation sidebar uses a line and station marker to identify the current section.

### Chapter cards

The Tour and Course group lessons in square cards with a flat panel surface and a 1px hairline. A labeled count and a progress strip above the lesson rows show completion. The cards use violet for Tour and amber for Course progress, then green for completion. A tinted row marks where to resume.

### Route diagrams

Use even strokes and rounded bends. A circle marks a terminal or interchange. Use the line color on its terminal rings and the strongest foreground on shared interchanges. Fill the center with the surrounding surface color. Where a line continues upstream, let the stroke enter from the edge. The brand covers apply the same geometry to the violet fork.

### Diagnostic badge

A compact coral badge sets the diagnostic code in bold JetBrains Mono. Error text sits alongside it. The badge uses Chalk ink in the light theme and Ink in the dark theme.

## Do's and Don'ts

- **Do** use the shared radius tokens for actions, compact controls, and standalone landing panels.
- **Do** preserve clear channels and use the wordmark for the surrounding theme.
- **Do** pair route colors, progress, and failure states with readable labels or messages.
- **Do** use circular stations at terminals and interchanges and label the route meanings.
