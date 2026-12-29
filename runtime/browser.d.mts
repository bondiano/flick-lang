export interface BrowserRoot {
  readonly model: unknown;
  readonly log: unknown;
  readonly commits: number;
  send(...messages: unknown[]): void;
  applyChunk(text: string): boolean;
  close(): void;
}
export function mount(container: Element, app: object, options: {
  project: unknown;
  validate: unknown;
  hydrate?: boolean | "markup";
  onCommand?: (cmd: unknown, signal: AbortSignal) => void;
  onCommit?: (model: unknown) => void;
  onError?: (error: unknown) => void;
  onRestart?: () => void;
}): BrowserRoot;
