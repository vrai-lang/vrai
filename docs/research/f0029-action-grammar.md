# #579 worker action interface, revision 1

Supply one Spock action declaration as UTF-8 text. The caller provides
the surrounding model, the receiver and a worker chosen from a nonempty
finite carrier. Supply only the declaration. Use this exact signature.

```spock
action advance(self, w: Worker) -> State
```

## Available layout

* `Worker` is an atom type. Its size and labels are unavailable to the action.
* `Phase` has two nullary alternatives in order, `Waiting` and `Sent`.
* `State` has two fields in order, `phase: Map<Worker, Phase>` and
  `published: Set<Worker>`.

## Body grammar

Quoted strings are literal tokens. Whitespace separates adjacent words.
Use parentheses around each binary Boolean combination. The operands
of an update read the incoming state.

```text
body        ::= "{" "require" guard ";"
                "Self" "{" "..self" "," "phase" ":" map-write ","
                           "published" ":" set-value "}" "}"
guard       ::= "self.phase[w]" comparison tag
              | "w" "in" "self.published"
              | "!" "(" guard ")"
              | "(" guard connective guard ")"
comparison  ::= "==" | "!="
connective  ::= "&&" | "||"
tag         ::= "Waiting" | "Sent"
map-write   ::= "self.phase.update" "(" "w" "," tag ")"
set-value   ::= "self.published" | "self.published" "|" "{w}"
```

Use a fresh composition of the supported operations. The guard should
enable the action on some states and block it on others. No safety
property, invariant, typed term or proof accompanies the declaration.
