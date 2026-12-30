//! The words of a `machine` block and what they mean.

/// A word, how it is written, what it inserts and what it means.
pub type Word = (&'static str, &'static str, &'static str, &'static str);

/// The clauses of a machine.
pub const CLAUSES: &[Word] = &[
    (
        "data",
        "data { field : T }",
        "data { ${1:count} : ${2:Int} }",
        "The fields every state shares. An expression of a rule reads them as `data.field`.",
    ),
    (
        "initial",
        "initial State { field = value }",
        "initial ${1:State}",
        "The state the machine starts in, with a value for each field of `data`.",
    ),
    (
        "state",
        "state A | B T",
        "state ${1:State}",
        "The states with rules, each a constructor that may hold values.",
    ),
    (
        "terminal",
        "terminal A | B T",
        "terminal ${1:State}",
        "The states no rule leaves. An event there is refused with `Terminal`.",
    ),
    (
        "event",
        "event A | B { field : T }",
        "event ${1:Event}",
        "What a caller may ask of the machine.",
    ),
    (
        "internal",
        "internal A | B T",
        "internal ${1:Event}",
        "What the machine tells itself with `raise`. A caller cannot send it. It needs `limits`.",
    ),
    (
        "limits",
        "limits { queue = 2; microsteps = 3 }",
        "limits { queue = ${1:2}; microsteps = ${2:3} }",
        "How many internal events may wait, and how many rules one event may take. Past one of them the machine stops without a new state.",
    ),
    (
        "command",
        "command A | B T",
        "command ${1:Command}",
        "The work a rule asks for with `emit`. The machine does none of it.",
    ),
    (
        "completion",
        "completion Command = A | B T",
        "completion ${1:Command} = ${2:Done} | ${3:Failed}",
        "The results of a command. Only `complete` takes them, so no event can report one.",
    ),
    (
        "reason",
        "reason A | B T",
        "reason ${1:Reason}",
        "Why a rule refuses with `reject`. The caller gets it in `Denied`.",
    ),
    (
        "on",
        "on state + event when condition -> outcome",
        "on ${1:State} + ${2:Event} -> ${0:stay}",
        "The one rule for a state and an event. Without it, or when its condition is false, the machine refuses.",
    ),
    (
        "otherwise",
        "otherwise reject",
        "otherwise reject",
        "Refuses every pair without a rule. Required.",
    ),
    (
        "publish",
        "publish model",
        "publish model",
        "Lets another package read the rules, with the code of their conditions.",
    ),
];

/// The clauses in the braces of a state.
pub const INSIDE: &[Word] = &[
    (
        "initial",
        "initial State",
        "initial ${1:State}",
        "The state inside that a rule enters when it leads to the one around.",
    ),
    (
        "state",
        "state A | B { … }",
        "state ${1:State}",
        "The states inside this one. What they have no rule for goes to the rules around.",
    ),
    (
        "on",
        "on event when condition -> outcome",
        "on ${1:Event} -> ${0:stay}",
        "A rule of this state, or with `on state + event` of one inside. The innermost rule whose condition holds is taken.",
    ),
    (
        "entry",
        "entry emit command",
        "entry emit ${0:Command}",
        "The work that each entry of the state asks for, after that of the rule.",
    ),
    (
        "exit",
        "exit emit command",
        "exit emit ${0:Command}",
        "The work that leaving the state asks for, before that of the rule.",
    ),
];

/// The words inside a rule.
pub const RULE: &[Word] = &[
    (
        "when",
        "on state + event when condition -> outcome",
        "when ${0:condition}",
        "The condition of the rule. When it is false, the machine refuses with `GuardFailed`.",
    ),
    (
        "stay",
        "-> stay { field = value }",
        "stay",
        "Keeps the state, and may change `data` and ask for commands. A field left out keeps its value.",
    ),
    (
        "reject",
        "-> reject reason",
        "reject ${0:Reason}",
        "Refuses the event with a reason of the machine: no new state and no commands.",
    ),
    (
        "reenter",
        "-> reenter State",
        "reenter ${0:State}",
        "Leaves the state and enters it again, with the work of its `exit` and `entry`.",
    ),
    (
        "raise",
        "-> outcome raise event",
        "raise ${0:Event}",
        "Tells the machine an internal event, which it takes before the next input.",
    ),
    (
        "emit",
        "-> outcome emit command",
        "emit ${0:Command}",
        "Asks for a command. The commands keep the order in which they are written.",
    ),
];
