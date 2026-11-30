//! REPL `:help` command reference text.

use std::io::{self, Write};

pub(super) fn write_help<WOut: Write>(stdout: &mut WOut) -> io::Result<()> {
    writeln!(
        stdout,
        "commands:\n  \
         :t <expr>        print the type of an expression without evaluating it\n  \
         :k <type>        print the kind of a type expression\n  \
         :i <name>        inspect a name, its definition, and instances in scope\n  \
         :browse [Mod]    list exports of a module (or the current session)\n  \
         :doc <name>      render documentation for a name or module\n  \
         :search [--all] <q> search functions by type signature or name\n  \
         :js [flags] <p>  show emitted JavaScript for a phrase (`--all`, `--debug`, `--release`)\n  \
         :go [flags] <p>  show emitted Go for a phrase (`--all`, `--debug`, `--release`)\n  \
         :lua [flags] <p> show emitted Lua for a phrase (`--all`, `--debug`, `--release`)\n  \
         :ir [flags] <p>  show portable IR (`--opt` for optimized IR, `--all`)\n  \
         :bc [flags] <p>  show prepared VM bytecode (`--all`, `--debug`, `--release`)\n  \
         :fix             preview safe fixes for the last failed phrase and confirm\n  \
         :fix!            apply safe fixes for the last failed phrase immediately\n  \
         :handle <expr>   install a session-wide effect handler\n  \
         :provide <expr>  install a session-wide service layer\n  \
         :bg <expr>       run a task in the background\n  \
         :jobs            list background jobs\n  \
         :kill <n>        stop background job <n> with finalization\n  \
         :backend [name]  list engines or switch the active REPL execution backend\n  \
         :restart         restart the active backend and restore declarations and plain-data `let!`\n  \
         :rerun <n>       re-run recorded phrase <n> (for example, to recreate a lost `let!` binding)\n  \
         :compare [opts] <expr>  compare an expression across backends (--backends, --pure)\n  \
         :time [--runs N] <expr> measure wall time (and VM counts or replay build/run split)\n  \
         :alloc [--check-leaks] <expr> measure exact tier-0 VM heap allocations, frees, reuse, RC, peak\n  \
         :profile [--interval N] [--folded f] <expr> sample VM frame stack with source-mapped profile\n  \
         :save <file.fl> [Mod]   save latest declarations and `let!` session to a checked `.fl` module\n  \
         :stash <file>    write the raw session transcript (including failed phrases) to a file\n  \
         :load <file>     load a `.fl` module or replay a stashed transcript into the session\n  \
         :reload          re-check changed modules and hot-swap compatible definitions\n  \
         :reload!         confirm a full reload and replay session declarations\n  \
         :module [M|-]    focus module M (with private names) or `-` to reset\n  \
         :redef <decl>    hot-swap an existing definition in place (or `with <fn>` to migrate)\n  \
         :migrate <c> <f> atomically migrate live state cell <c> with pure function <f>\n  \
         :edit [n]        open phrase `n` (or the last phrase) in `$VISUAL`/`$EDITOR` and submit if changed\n  \
         :image save|load <file.fvm>  persist or restore the live VM session image\n  \
         :output          show full stdout buffered from the last truncated phrase\n  \
         :paste           read raw lines until Ctrl-D or `:end` and evaluate together\n  \
         :set [opt val]   configure `editmode`, `print-depth`, `print-width`, `timeout`, `replay-effects`, `redef-mode`\n  \
         :quit / :q       exit the REPL"
    )?;
    stdout.flush()
}
