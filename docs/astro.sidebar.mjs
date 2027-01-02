// The sections of the documentation; the sidebar draws each one as a line of its pages.
import { readFileSync } from "node:fs";
import path from "node:path";

const reference = (name) => ({ slug: `reference/${name}` });
// The tour's order is its index's, and each course's its own; Back and Next follow the sidebar. From the
// site's root, as their loaders read them: `llms.txt` bundles this module where its own URL means nothing.
const tour = JSON.parse(readFileSync(path.join(process.cwd(), "tour/index.json"), "utf8"));
const courseIndex = JSON.parse(readFileSync(path.join(process.cwd(), "course/index.json"), "utf8")).courses;

const courseSlug = (course, page) => (course.base ? `course/${course.base}/${page}` : `course/${page}`);
const courseSidebar = (course) => ({
  label: course.en,
  translations: { ru: course.ru },
  items: [
    ...(course.base ? [{ slug: `course/${course.base}` }] : []),
    ...course.lessons.map((lesson) => ({
      label: lesson.en,
      translations: { ru: lesson.ru },
      items: [
        ...(lesson.page ? [{ slug: courseSlug(course, lesson.page) }] : []),
        ...lesson.exercises.map((exercise) => ({ slug: courseSlug(course, exercise.replace("/", "-")) })),
      ],
    })),
  ],
});

export const sidebar = [
  {
    label: "Tour",
    translations: { ru: "Тур" },
    items: [
      { slug: "tour" },
      ...tour.chapters.map((chapter) => ({
        label: chapter.en,
        translations: { ru: chapter.ru },
        items: chapter.lessons.map((lesson) => ({ slug: `tour/${lesson.id}` })),
      })),
    ],
  },
  {
    label: "Course",
    translations: { ru: "Курс" },
    items: [
      { slug: "course" },
      ...courseIndex.map(courseSidebar),
    ],
  },
  {
    label: "Get started",
    translations: { ru: "Начало работы" },
    items: [
      { slug: "start" },
      { slug: "start/flick-in-y-minutes" },
      { slug: "start/getting-started" },
      { slug: "start/why" },
      { slug: "principles" },
    ],
  },
  {
    label: "Handbook",
    translations: { ru: "Руководство" },
    items: [
      { slug: "handbook/designing-with-effects" },
      { slug: "handbook/typed-dsl" },
      { slug: "handbook/gadts-for-dummies" },
      { slug: "handbook/type-level-examples" },
      { slug: "handbook/blow-your-mind" },
      { slug: "handbook/add-polynomials" },
      { slug: "handbook/peano-numbers" },
      { slug: "handbook/the-knights-tour" },
      {
        label: "The Monadic Way",
        translations: { ru: "Монадический путь" },
        items: [
          { slug: "handbook/the-monadic-way" },
          { slug: "handbook/the-monadic-way/part-1" },
          { slug: "handbook/the-monadic-way/part-2" },
        ],
      },
      { slug: "handbook/all-about-monads" },
      { slug: "handbook/hot-reload-http" },
      { slug: "handbook/vm-tiers" },
      { slug: "handbook/verified-refactoring" },
      { slug: "handbook/independent-releases" },
      { slug: "handbook/upgrading" },
    ],
  },
  {
    label: "Reference",
    translations: { ru: "Справочник" },
    items: [
      {
        label: "Language",
        translations: { ru: "Язык" },
        items: ["syntax", "types", "numbers", "bindings", "gadts", "classes", "proofs", "effects", "services", "regions", "resources", "ownership", "modules"].map(reference),
      },
      { slug: "reference/errors" },
      {
        label: "Package API",
        translations: { ru: "API пакета" },
        items: [{ label: "Standard library API", translations: { ru: "API стандартной библиотеки" }, link: "/api/" }],
      },
      {
        label: "Runtime",
        translations: { ru: "Среда выполнения" },
        items: ["stdlib", "collections", "buffers", "runtime"].map(reference),
      },
      {
        label: "Specification",
        translations: { ru: "Спецификация" },
        items: [{ autogenerate: { directory: "spec" } }],
      },
    ],
  },
  {
    label: "Guides",
    translations: { ru: "Задачи" },
    items: ["ui", "cli-dsl", "testing", "http-api", "rpc", "server-fn", "route", "form", "machine", "machine-spec", "observability", "schema", "sql", "devices", "ffi"].map(reference),
  },
  {
    label: "Tools",
    translations: { ru: "Инструменты" },
    items: [
      { slug: "play" },
      { slug: "repl" },
      { slug: "snippet" },
      ...["cli", "repl", "project", "backends", "fp-benchmarks", "vm", "vm-graphics", "plugins", "commands", "editor", "agents", "codegen", "kernel", "iface"].map(reference),
      { slug: "contributing/testing" },
      { slug: "contributing/implementation-decisions" },
    ],
  },
];
