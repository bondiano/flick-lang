//! Command and keyboard reference for the native REPL.

pub(super) const HELP: &str = "\
Writing and editing
  Enter                  Run a complete line or continue a multiline phrase
  Blank line + Enter     Submit a complete multiline phrase
  Alt+Enter              Submit even when the phrase looks incomplete
  Shift+Enter            Insert a newline (terminal support varies)
  Tab / Shift+Tab        Indent or dedent leading whitespace, otherwise complete
  Alt+Q                  Reindent the current phrase
  Alt+E                  Recall the last error at its location from an empty prompt
  While typing           Show the matching bracket and the active argument type
  ↑ / ↓                  Move within the phrase, then through history
  Home / End             Move to the start or end of the current line
  Ctrl+R                 Search the history
  Ctrl+C                 Cancel input or interrupt evaluation
  Ctrl+D                 Exit from an empty prompt
  :paste                 Read a block verbatim until :end or Ctrl+D

Finding names and documentation
  :ls [prefix|Module]    List visible names and modules, or narrow the list
  :doc <name>            Show a signature and its /// documentation
  :browse [Module]       List exports of a module or the current session (:b)
  :search [--all] <q>    Search for functions by type signature or name
  :t <expr>              Show the type of an expression (:type)
  :k <type>              Show the kind of a type (:kind)
  :i <name>              Inspect a name, its definition, and instances (:info)
  :deps <name>           List the definitions a value uses directly
  :dependents <name>     List the definitions and phrases that use a value directly
  :impact <name>         Trace an edit of a value to every definition and phrase it reaches

Inspecting and debugging code
  :bc [flags] <phrase>   Browse VM bytecode (:bytecode)
                         a expands session code, Enter follows a link, e edits
  :ir [flags] <phrase>   Show portable IR (use --opt for optimized IR)
  :js [flags] <phrase>   Show emitted JavaScript
  :go [flags] <phrase>   Show emitted Go
                         View flags include --all, --debug, and --release
  :tui [expr]            Open the terminal inspector, optionally at an expression
  :debug <expr>          Step through an expression in the VM inspector
  :fix / :fix!           Preview or immediately apply safe fixes for the last error
  :output                Show full stdout from the last truncated phrase

Breakpoints (VM backend)
  :break <Module.fn|fn>  Stop on entry to a function
  :break <file.fl>:<n>   Stop on a line of a loaded file
  :break op <Effect.op>  Stop before a perform of an operation
  :break machine <Module> [refused]
                         Stop at each step of a machine, or at those it refuses
  :break error           Stop on a raised error or defect, before finalizers
  :breaks / :delete <n>  List breakpoints or remove one
  :continue / :abort     Run on, or end the phrase running its finalizers
  :step / :next          Go to the next line, into or over calls
  :finish                Run until the function returns and print the result
  :stack [--handlers]    List frames, with the operations their handlers handle
  :frame <n> / :locals   Select a frame or print its values

Running and measuring
  :handle <expr>         Install a session-wide effect handler
  :provide <expr>        Install a session-wide service layer
  :bg <expr>             Start a task in the background
  :jobs / :kill <id>     List or stop background jobs
  :backend [name]        List or switch execution backends
  :restart               Restart the backend and restore the session
  :rerun <n>             Re-run recorded phrase n
  :compare [--backends LIST] [--pure] <expr>
                         Compare results across backends
  :time [--runs N] <expr>
                         Measure wall time and backend counters
  :alloc [--check-leaks] <expr>
                         Count VM heap allocations, frees, reuse, and RC
  :profile [--interval N] [--folded FILE] <expr>
                         Sample VM frames and optionally export folded stacks

Files and session settings
  :save <file.fl> [Mod]  Save the latest declarations as a checked module
  :promote <name> <Mod>  Preview moving a definition, with the session ones
                         it uses, into a project module; :promote apply writes it
  :stash <file>          Save the session transcript, including failed phrases
  :load <file>           Load a Flick module or replay a transcript
  :reload / :reload!     Hot-swap compatible modules or confirm a full reload
  :pin [dir] [ref...]    Run the session on code pinned in a store: build the
                         project into dir, or rebase onto refs; alone, list
                         the pin. A pinned :reload builds and re-pins
  :watch <expr>          Pin a pure project expression, refreshed on reload
  :watches / :unwatch <n>
                         List pinned expressions or unpin one
  :test [--affected] [--list] [--filter TEXT] [--seed N] [PATHS]
                         Run the project's tests of the accepted revision;
                         --affected: those its last change reaches
  :module [M|-]          Focus a module or reset focus
  :redef <decl>          Hot-swap an existing definition
  :migrate <cell> <fn>   Atomically migrate the contents of a live cell
  :edit [n]              Edit phrase n (or the last phrase) in your editor
  :image save|load FILE  Persist or restore a live VM image
  :set [option value]    Show or change session options
  :?                     Open this guide (:help, :h)
  :q                     Exit the REPL (:quit)";
