# CGES — Concurrent Game Equilibrium Synthesizer

![License](https://img.shields.io/badge/license-MIT-blue.svg)
[![Lean proofs](https://github.com/arfarhadi/CGES/actions/workflows/lean.yml/badge.svg?branch=master&event=push)](https://github.com/arfarhadi/CGES/actions/workflows/lean.yml)
[![Open in Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/arfarhadi/CGES/blob/master/demo/CGES.ipynb)

CGES synthesizes Nash equilibria for concurrent games with Linear Temporal
Logic (LTL) objectives. It represents the strategies as port automata and
lets you explore alternative moves while keeping the payoff fixed.

| Topic | Question | Result |
| --- | --- | --- |
| [Rational synthesis](#rational-synthesis) | Which objectives can the agents achieve in equilibrium? | Feasible payoffs and strategy profiles |
| [Port automata](#port-automata) | What should the agents do during play and after a deviation? | A graph of joint moves and responses |
| [Contrastive questions](#contrastive-questions) | Could the agents use a different move and keep the same payoff? | An alternative strategy profile or a failed search |

[Formal proofs in Lean 4](#formal-proofs-in-lean-4) · [Complexity](#time-and-space-complexity) · [Installation](#installation) · [Multipunish worked example](#multipunish-worked-example) · [PRALINE comparison](#praline-and-cges-on-multipunish) · [EVE comparison](#eve-and-cges-on-multipunish) · [Automated market making](#automated-market-making) · [Ambiguous Deviation](#ambiguous-deviation) · [Command-line options](#command-line-options) · [Research materials](#research-and-presentation-materials)

## Run CGES in your browser

[Open the interactive demo in Google Colab](https://colab.research.google.com/github/arfarhadi/CGES/blob/master/demo/CGES.ipynb) · [View the notebook source](demo/CGES.ipynb)

1. Sign in to Google, use a CPU runtime and select **Runtime → Run all**. The first cell builds CGES and Oink in a temporary Linux environment. Allow several minutes. Nothing needs to be installed on your computer.
2. Compare the original port automaton with the result of trying the first alternative at `HS_0`. Bold edges show the prescribed moves.
3. In the second cell, choose **query**, **multipunish** or **forte-fig1** and run that cell again. Clear **commands** to see the original graph, or enter a state ID to list its moves. For example, try `GS_0 1` if that state and option are available.

Each run starts a fresh session. To keep restrictions across queries, choose **cumulative** and enter all commands in order in the same cell. See [interactive queries](#interactive-queries) for examples.

## Rational synthesis

Each agent earns 1 if the infinite play satisfies its LTL objective and 0
otherwise. A strategy specifies how an agent acts after each history.
A strategy profile is a Nash equilibrium when no agent can increase its
payoff by changing its strategy alone, even over multiple steps.

CGES takes a deterministic concurrent game, individual objectives and an
optional system property. You can fix the desired payoff or leave entries
open. For each candidate, CGES needs both a play realizing that payoff and
responses that prevent profitable unilateral deviations.

### How the synthesis works

At a high level, CGES follows these steps:

1. **History game:** lifts the concurrent game with the information needed to evaluate prefix-dependent LTL objectives.
2. **Suspect game:** models compliance and possible unilateral deviations by agents.
3. **Parity game:** combines the suspect game with a deterministic parity automaton for the relevant punishment condition and solves the resulting two-player game.
4. **Safe transition system and run graph:** projects the winning region, combines the safe system with a nondeterministic Büchi automaton for the desired payoff conditions, and searches for an accepting lasso.
5. **Port Automaton construction:** packages the equilibrium path and the associated punishment behavior as a coordination connector.

Lasso search can use bounded model checking (BMC) or SCC-based search, depending on the configured run-graph solver.

## Port automata

A port automaton (PA) represents the synthesized strategy profile as a
coordination connector. Each transition carries a joint move in agent order.
Following the prescribed moves from the initial state reveals the equilibrium
play. To inspect how agents respond to a deviation, follow the corresponding
deviation edge and then read the prescribed moves on that branch.

| PA state | What it records | What to inspect |
| --- | --- | --- |
| `HS_*` | A history state and a Büchi automaton state | The finite prefix and repeating cycle of the equilibrium play |
| `GS_*` | A punishment game vertex, including possible deviators and automaton memory | Which responses prevent a deviator from improving its payoff |

Several PA states can represent one game state. For example, observing a
move can narrow the set of possible deviators even when the game later
returns to a familiar state.

The [IAL 2026 paper](IALC2026-ShortPaper.pdf) studies determinism for these
connectors. For a given state and move label, the successor is unique when
defined, except at the first detection of a deviation. There, different
automaton histories can yield several valid punishment vertices. Subsequent
punishment transitions are deterministic for each label.

## Contrastive questions

Given a PA state and its prescribed move, choose an alternative and ask
whether an equilibrium with the same payoff still exists. Each question
starts from the original profile. CGES restricts one state, reuses synthesis
results and searches again. An equilibrium question restricts a move on
the run graph. A punishment question restricts a proposal in the parity game.

A successful answer can retain the state with the requested move or avoid
it entirely. A failed search rules out the requested restriction for this
payoff. The worked example explains each outcome using the game graph.

## Formal proofs in Lean 4

Each algorithm has a `total_correctness` theorem. The [formalization guide](formalization/README.md) lists the assumptions and supporting proofs.

| Algorithm | What Lean checks |
| --- | --- |
| [1. Rational synthesis](formalization/Algorithm1.lean) | For a fixed Boolean payoff and global LTL requirement, the search succeeds exactly when a Nash equilibrium satisfies both. Each accepting lasso yields a finite-memory strategy profile. The proof bounds graph exploration. |
| [2. Port automata](formalization/Algorithm2.lean) | Construction terminates on finite inputs. The automaton preserves the equilibrium outcome and represents every unilateral deviation by a losing agent, including the prescribed punishment response. |
| [3. Contrastive questions](formalization/Algorithm3.lean) | A successful query preserves the payoff and global requirement. Bounded search succeeds exactly when the restricted run graph admits an accepting play with winning punishments for every deviation entry. Independent queries start from the original solution. Cumulative queries retain successful restrictions, even if a state disappears and later returns. Failed queries leave the session unchanged. |

**What happens when the diagram hides memory?** [Compact.lean](formalization/Compact.lean) gives the conditions for preserving labelled paths when merging states. [CompactTests.lean](formalization/CompactTests.lean) shows how merging can introduce an extra path. [Choices.lean](formalization/Choices.lean) proves that choosing among certified punishment entries consistently with public observations preserves Nash equilibrium, provided the agents then follow the certified punishment strategy.

**Scope.** The proofs concern the mathematical algorithms on finite games. They assume correct LTL translations and a parity solution accepted by the [certificate checker](formalization/Certificate.lean). Termination covers bounded searches and finite query sequences with a terminating solver. The proofs do not verify the Java implementation or external tools.

### Check the proofs locally

Install [elan](https://github.com/leanprover/elan) and run these commands from the repository root in a POSIX shell. The [toolchain file](formalization/lean-toolchain) selects Lean 4.19.0.

```sh
set -e
cd formalization
lean --version
lake build
lake env lean Check.lean
for test in *Tests.lean; do
  lake env lean "$test"
done
```

Lake builds the proof modules. [Check.lean](formalization/Check.lean) prints the axioms used by the selected declarations. Each of the three main theorems should list only `propext`, `Classical.choice` and `Quot.sound`. A dependency on `sorryAx` would indicate an unfinished proof. The final loop runs the examples, including [independent and cumulative query tests](formalization/Algorithm3Tests.lean).

## Time and space complexity

The following bounds describe the default SCC search and the work added by each later stage. They count graph records and operations assuming constant-time indexed access and expected constant-time hashing. [Complexity.lean](formalization/Complexity.lean) proves 18 counting and cost bounds under explicit hypotheses. The Java analysis also depends on how often the code generates successors. JVM allocation and the internal costs of Owl, Oink and Z3 are outside the Lean proofs.

Let `A` be the maximum number of joint moves per state. Write `R, F` for run graph vertices and edges, and `P, E` for parity game vertices and edges.

| Algorithm | Time | Space |
| --- | --- | --- |
| Rational synthesis | With `u` unspecified payoffs, CGES tries up to `2^u` assignments. Each attempt includes LTL translation, game construction, parity solving when needed and lasso search. | Shared history and suspect data plus peak working space and any retained solutions. An explicit run graph takes `O(R + F)` records. Java can also retain `O(R²)` cycle entries. |
| Port automaton | With indexed labels, traversal and output take `O(R + P + E + d + z + L)` for `d` initial deviation links, `z` two-step punishment paths and output length `L`. Java can spend an additional `O((d + z) A n)` checking moves for `n` agents. | At most `R + P` displayed states and `R + d + z` grouped edges. The writer streams the text and keeps the reachable strategy graph, indexes and temporary labels. |
| Contrastive queries | Both modes reuse the automata and repeat lasso search. A punishment query also scans the parity game and calls Oink again. Successful queries add the cost of port output. | Reuse the base graphs and add search and output workspace. Punishment queries also need `O(P + E)` graph records plus solver workspace. Cumulative rules occupy `O(k)` entries after `k` requests. |

**Synthesis.** With `H` history states, `B` NBA states and at most `b` NBA edges per valuation and source, [the product](formalization/Complexity.lean#L149-L164) has `R ≤ H × B` and `F ≤ R × A × b`. Finding any accepting lasso on an explicit graph takes `O(R + F)` time and `O(R)` auxiliary space. CGES searches for short cycles from multiple accepting roots. [The repeated searches](formalization/Complexity.lean#L39-L45) can expand up to `R²` vertices in total, counting revisits. Each expansion can regenerate successors. The [previous scan](formalization/Complexity.lean#L104-L109) could cost `O(n A³)` per newly processed suspect state. [SuspectGame](src/main/java/com/cges/graph/SuspectGame.java#L98-L106) now visits each destination once per proposal. Its move groups partition at most `A` moves, so checking all proposals costs `O(n A²)` under the indexing assumptions above.

**Port automaton.** A positional response selects one proposal per punishment source. Each proposal has at most `A` responses, so [the projection](formalization/Complexity.lean#L26-L54) gives `z ≤ P × A`. The extra Java scan recovers joint-move labels from the original game.

**Queries.** Starting with no rules, the [copying model](formalization/Complexity.lean#L58-L100) counts `k` entries for independent requests and at most `k(k+1)/2` for cumulative requests. [Equality holds](formalization/Complexity.lean#L165) when every request succeeds and the full list is copied. Java copies only the affected map. These counts cover rule copying alone.

### Verify the complexity bounds

The [full verification commands](#check-the-proofs-locally) include these proofs. For a focused check from the repository root with elan installed, run

```sh
set -e
cd formalization
lake build Complexity
lake env lean Check.lean > axioms.log
grep 'CGES.Cost\.' axioms.log
```

Expect 18 declarations in the `CGES.Cost` namespace. None should depend on `sorryAx`. The [Lean workflow](.github/workflows/lean.yml) checks the combined axiom log automatically.

## Multipunish worked example

The [Multipunish model](data/models/multipunish.json) uses three agents.
All moves and payoffs below follow the order **(A1, A2, A3)**.

### Agent objectives in LTL

In linear temporal logic, $\mathbf{F}$ means “eventually” and $\mathbf{G}$
means “always”. Thus $\mathbf{F}\mathbf{G}\,p$ means that from some point
onward, $p$ holds at every step. The symbol $\lor$ means “or”.

| Agent | LTL objective | When the agent wins |
| --- | --- | --- |
| A1 | $\mathbf{F}\mathbf{G}\,s_1$ | Play eventually reaches `s1` and stays there forever. |
| A2 | $(\mathbf{F}\mathbf{G}\,s_5) \lor (\mathbf{F}\mathbf{G}\,s_7)$ | Play eventually stays in `s5` forever or stays in `s7` forever. |
| A3 | $(\mathbf{F}\mathbf{G}\,s_2) \lor (\mathbf{F}\mathbf{G}\,s_5)$ | Play eventually stays in `s2` forever or stays in `s5` forever. |

Both A2 and A3 can win at `s5`. Once play settles there, A1 loses and
the payoff is **(0, 1, 1)**.

### Concurrent game

![Multipunish game with nine states, two moves from s0 to s3 and two possible responses at s6](docs/multipunish/game.svg)

Play starts at `s0`. Each arrow lists a joint move in order (A1, A2, A3).
Teal circles mark the states where the atomic proposition of the same name
holds. The two moves from `s0` to `s3` illustrate the equilibrium query below.
The branches from `s6` to `s7` and `s8` illustrate the punishment query.
[Game DOT](docs/multipunish/game.dot)

### Synthesize equilibria

After [installation](#installation), run the following command from the project root.

```bash
cges --game data/models/multipunish.json
```

All three payoff fields are open (`?`). CGES reports four equilibrium
payoffs among the eight Boolean assignments. Here `W` means 1 and `L` means 0.

| Payoff code in agent order | Payoff | Where equilibrium play can settle |
| --- | --- | --- |
| `LLL` | (0, 0, 0) | `s4` or `s8` |
| `WLL` | (1, 0, 0) | `s1` |
| `LWL` | (0, 1, 0) | `s7` |
| `LWW` | (0, 1, 1) | `s5` |

Why is **(0, 0, 1)** missing? The only way to realize it is to open with
`(b, a, a)` and stay in `s2`. A1 could switch to `a` alone, reach `s1`
and win. No subsequent response could undo that move. This illustrates why
synthesis must check incentives even when the desired play exists.

### Read the synthesized strategies

Export one DOT file per payoff. Graphviz can render the two profiles below.

```bash
cges --game data/models/multipunish.json --write-dot-sol 'pa-%A.dot'
dot -Tsvg pa-LWW.dot -o pa-LWW.svg
dot -Tsvg pa-WLL.dot -o pa-WLL.svg
```

The illustrations use indexed states from the interactive session and add
color for readability. Compare how the same game state `s3` serves different
roles. For **(0, 1, 1)** it lies on the equilibrium path. For **(1, 0, 0)**
it appears only after a deviation.

### Original port automaton

Each box shows the PA state ID above its game state. Blue boxes form the
equilibrium path. The dashed edge shows a deviation into the amber punishment
branch. Green highlights show changes in the query results.
The diagrams retain all transitions. The linked DOT files include the full
automaton labels.

![Original PA with equilibrium path s0 to s3 to s5 and punishment path s6 to s7](docs/multipunish/original.svg)

#### Why the original strategy profile is a Nash equilibrium

Following the prescribed moves gives `s0 → s3 → s5 → s5 → …`. Staying in
`s5` satisfies A2 and A3's objectives and violates A1's, giving **(0, 1, 1)**.

A Nash equilibrium requires that no agent can improve its own payoff by
changing its strategy alone while the others keep theirs. A2 and A3 already
earn the maximum Boolean payoff of 1. Only A1 could improve, and doing so
would require eventually staying in `s1`.

| Where could A1 first deviate? | What happens with A2 and A3 following their strategies? |
| --- | --- |
| `s0` | The opening move is `(a, b, a)`. Reaching `s1` requires `(a, a, a)`, which would require A2 to change. The game has no transition for `(b, b, a)` at `s0`. |
| `s3` | A1 can switch from `b` to `a`, changing `(b, b, a)` to `(a, b, a)`. This takes play to `s6` instead of `s5`. |
| `s5` | The only move is `(a, a, a)`, which loops back to `s5`. |

After the deviation at `s3`, the prescribed response at `s6` is `(a, a, a)`,
leading to `s7`. Only A3 can change the destination at `s6`, and `s7` has
only a self-loop. Even if A1 changes its entire continuation strategy, it
still earns 0. No agent has a profitable unilateral deviation.

[Original DOT](docs/multipunish/original.dot)

### Original port automaton for payoff (1, 0, 0)

![Equilibrium play stays in s1. Deviations by A2 or A3 reach GS_0 at s3, where the prescribed response leads to s4.](docs/multipunish/original-100.svg)

#### Why the payoff (1, 0, 0) is a Nash equilibrium outcome

The prescribed opening `(a, a, a)` gives the blue path `s0 → s1 → s1 → …`.
Only A1 achieves its objective. To check for a Nash equilibrium, let one
agent change its entire strategy while the other two keep theirs, including
their responses to deviations.

- **A1** already earns 1, the maximum Boolean payoff.
- **A2** can open with `b`, producing `(a, b, a)` and reaching `GS_0` (`s3`).
  With A1 and A3 playing `a`, A2 can play `a` and reach `s4`, or deviate
  again with `b` and reach `GS_4` (`s6`). At `s6`, A3 plays `b`, so the
  only compatible move is `(a, a, b)` to `s8`. A2 cannot force `s7`, which
  requires A3 to play `a`, or `s5`, which requires A1 to play `b` at `s3`.
  Both possible outcomes, `s4` and `s8`, leave A2 with 0.
- **A3** can open with `b`, producing `(a, a, b)` and reaching the same
  `GS_0` (`s3`). With A1 and A2 playing `a`, the only legal move there is
  `(a, a, a)` to `s4`. A3 can reach neither `s2` nor `s5` and earns 0.

The states `s1`, `s4` and `s8` have only self-loops. Anyone who follows the
opening move therefore has no later opportunity to change the outcome.
Even repeated deviations by a single agent cannot improve that agent’s
payoff. The strategy profile encoded by this PA is a **Nash equilibrium**.

[Original DOT for (1, 0, 0)](docs/multipunish/original-100.dot)

### Compare alternative moves

Each row starts from the original PA for its payoff. Expand a question
below to see the reasoning and the resulting diagram when one exists.

| Payoff | State | Alternative | Answer |
| --- | --- | --- | --- |
| (0, 1, 1) | HS_0 | (a, a, b) | Same destination at the opening |
| (0, 1, 1) | GS_1 | (a, a, b) | Different punishment destination |
| (0, 1, 1) | HS_0 | (a, a, a) | Fails because the payoff changes |
| (1, 0, 0) | GS_0 | (a, b, a) | Different response at s3 |
| (1, 0, 0) | GS_4 | (a, a, a) | The PA avoids GS_4 but retains s6 |
| (1, 0, 0) | GS_0 | (b, b, a) | Fails because deviation becomes profitable |

### Equilibrium query

<details>
<summary>Can a different opening still reach s3?</summary>

![The opening move at HS_0 changes to (a, a, b) and still reaches s3](docs/multipunish/equilibrium.svg)

At `HS_0` (`s0`), replace `(a, b, a)` with `(a, a, b)`. Both moves lead to
`s3`, so play still settles in `s5` and yields **(0, 1, 1)**.

**Why Nash equilibrium is preserved.** The new opening changes the actions of
both A2 and A3. With A3 now playing `b`, A1 cannot produce the move
`(a, a, a)` needed to reach `s1`. Switching A1's action to `b` would give
`(b, a, b)`, which has no transition at `s0`. From `s3` onward the original
analysis applies unchanged. A1's only deviation leads through `s6` to `s7`,
and A2 and A3 already earn 1.

[Equilibrium query DOT](docs/multipunish/equilibrium.dot)

</details>

### Punishment query

<details>
<summary>Can the punishment end in s8 instead of s7?</summary>

![The original opening move is restored and the response at s6 now leads to s8](docs/multipunish/punishment.svg)

Start again from the original PA, keeping the opening move `(a, b, a)`.
At `GS_1` (`s6`), replace `(a, a, a)` with `(a, a, b)`. This changes the
response to A1's deviation at `s3` from a move to `s7` to a move to `s8`.

**Why Nash equilibrium is preserved.** The equilibrium path never visits
`s6`, so it still ends in the loop at `s5` and yields **(0, 1, 1)**.
A1 still cannot reach `s1` at the opening. If A1 deviates at `s3`, A3's
action `b` at `s6` now sends play to `s8`, where the only move is a self-loop.
A1 therefore still earns 0 after deviating. A2 would lose at `s8`, but
A2 already earns 1 on the equilibrium path. The Nash test compares each
agent's unilateral deviations with that agent's equilibrium payoff.

[Punishment query DOT](docs/multipunish/punishment.dot)

</details>

### Unsuccessful equilibrium query

<details>
<summary>Why does the all-a opening change the payoff?</summary>

Can the agents open with `(a, a, a)` at `HS_0` and still achieve **(0, 1, 1)**?
CGES reports the following result.

```text
No equilibrium for this payoff under the restriction
```

Every play starts at `HS_0` (game state `s0`), so the solver cannot avoid
the queried state. The move `(a, a, a)` leads directly to `s1`, whose only
outgoing transition is a self-loop. This forces the play `s0 → s1 → s1 → …`.

A1 now satisfies its objective by staying in `s1`. A2 can never reach `s5`
or `s7`, and A3 can never reach `s2` or `s5`. The resulting payoff is
**(1, 0, 0)**. No continuation or punishment strategy can restore the
requested payoff, even when all agents follow the prescribed moves.
This rules out a Nash equilibrium with **(0, 1, 1)** under this opening.
CGES leaves the original PA intact and writes no new diagram.

</details>

### Try the three queries for (0, 1, 1)

```bash
cges --game data/models/multipunish.json --query results
```

Enter `next` until CGES prints `[A1:L,A2:W,A3:W]`. In the run shown here,
the three independent queries use these inputs.

| Query | Original state | Option | Requested move |
| --- | --- | --- | --- |
| Equilibrium | `HS_0` | `2` | `(a, a, b)` |
| Punishment | `GS_1` | `1` | `(a, a, b)` |
| Unsuccessful equilibrium | `HS_0` | `1` | `(a, a, a)` |

Each query starts from the original PA. State IDs and the solver's initial choices can vary.
Check the move labels before selecting an option. For example, the state
at `s6` is called `GS_2` in the last diagram.

### Successful punishment query for payoff (1, 0, 0)

<details>
<summary>Can the response at s3 lead to s6?</summary>

At `GS_0` (game state `s3`), can we replace the original response `(a, a, a)`
with `(a, b, a)`? **Yes.** The green arrow now leads to `GS_6` (`s6`).
The old response to `s4` remains possible only if A2 deviates again.

![The new response at GS_0 leads to GS_6 and then s8. Further deviations can lead to s4 or s7.](docs/multipunish/punishment-100.svg)

[Resulting port automaton in DOT format](docs/multipunish/punishment-100.dot)

**Why the Nash equilibrium survives.** The blue path still follows
`s0 → s1 → s1 → …`, giving **(1, 0, 0)**. A1 already earns 1. Since
`s1` has only a self-loop, A2 or A3 must deviate at the opening to change
the outcome. Either can reach `s3`, but their options then differ.

| Agent deviating alone | Possible continuations from `s3` | Why the agent still earns 0 |
| --- | --- | --- |
| A2 | Play `a` to reach `s4`, or play `b` to reach `s6` and then `s8`. | A1 plays `a` at `s3`, ruling out `s5`. A3 plays `b` at `s6`, ruling out `s7`. |
| A3 | Follow the only legal response with A1 and A2 fixed at `s3`, reaching `s6`. There A3 can choose `a` for `s7` or `b` for `s8`. | Both states are absorbing. A3 needs `s2` or `s5`. |

The dashed edge to `s7` matters because **A2 would win there, but only A3
can choose that edge**. A2 cannot force it alone, and A3 gains nothing by
taking it. Thus neither agent can profit even by deviating repeatedly.

**To reproduce**, select `[A1:W,A2:L,A3:L]` in the query session. In the
original PA, enter `GS_0` and select `(a, b, a)` (option `1` in this run).
If the IDs differ, use the punishment state at `s3` reached from `HS_0`.

</details>

### Punishment query at GS_4

<details>
<summary>How can the solution avoid the queried PA state?</summary>

Return to the [original PA for (1, 0, 0)](docs/multipunish/original-100.dot).
At `GS_4` (game state `s6`), request `(a, a, a)` in place of `(a, a, b)`.
CGES finds an equilibrium with the same payoff **by avoiding the queried
PA state**. The game state `s6` remains reachable.

![The new PA reaches s6 at GS_6 with suspects A2 and A3. The solid arrow leads to s8 and the dashed arrow to s7.](docs/multipunish/gs4.svg)

**Why the state changes.** In the original PA, reaching `s6` requires a
second deviation at `s3` by A2. That identifies A2 as the sole suspect at
`GS_4`. Simply prescribing `(a, a, a)` there would let A2 reach `s7` and win.

Instead, CGES changes the response one step earlier. At `GS_0` (`s3`),
`(a, b, a)` now leads to `s6` without a second deviation. Either A2 or A3
could have caused the initial deviation, so the highlighted state `GS_6`
has suspect set `{A2, A3}`. The restriction applies only to the original
`GS_4`. At `GS_6`, the solid arrow prescribes `(a, a, b)` to `s8`.
The requested `(a, a, a)` appears only as a deviation from that state.

**Why Nash equilibrium holds.** The equilibrium play stays in `s1` after
the opening, so A1 already earns 1. If A2 deviates alone, it can end up
in `s4` or `s8`. Only A3 can redirect play from `s6` to `s7`, where A2
would win. If A3 deviates alone, it can reach `s7` or `s8`, neither of
which satisfies its objective. Both agents still earn 0 after any unilateral
deviation.

**To reproduce**, choose `[A1:W,A2:L,A3:L]` and select `GS_4` followed by
option `1` in the illustrated original PA. If IDs vary, look for `s6` with
A2 as the sole suspect. This independent query produced the
[same DOT output](docs/multipunish/punishment-100.dot) as the preceding
`GS_0` query in this run.

</details>

### Unsuccessful punishment query

<details>
<summary>Why would a response leading to s5 reward a deviation?</summary>

For **(0, 1, 1)**, both responses at `s6` keep A1 from winning.
For **(1, 0, 0)**, return to `GS_0` in the [original PA](docs/multipunish/original-100.svg).

**What if the response at `s3` were `(b, b, a)`?** This move leads to the
absorbing state `s5`. Either losing agent could then profit by changing only
its own opening action and following the prescribed strategy afterward.

| Agent deviating alone | Opening move after deviation | Play under the requested response | Deviator’s payoff |
| --- | --- | --- | --- |
| A2 | `(a, b, a)` | `s0 → s3 → s5 → s5 → …` | 0 → 1 |
| A3 | `(a, a, b)` | `s0 → s3 → s5 → s5 → …` | 0 → 1 |

Without a deviation, the payoff would still be **(1, 0, 0)**. The proposed
response fails because it rewards a unilateral deviation. CGES cannot avoid
this problem by changing the equilibrium path. The only way for A1 to win
is to enter `s1` directly from `s0`, and that opening always permits both
deviations to the same punishment state.

**To reproduce**, start a fresh query session with the [Multipunish command](#try-the-three-queries-for-0-1-1).
Enter `next` until the payoff is `[A1:W,A2:L,A3:L]`. In the original DOT
file, find the punishment state at `s3` reached from `HS_0` (`GS_0` in
this run). Select `(b, b, a)` there. CGES reports

```text
No equilibrium for this payoff under the restriction
```

</details>

### PRALINE and CGES on Multipunish

Both solvers prescribe the same moves along each equilibrium path. **Their punishments differ.**
The diagrams pair [PRALINE](https://github.com/romainbrenguier/Praline/tree/430b2ceb30166cb5fcb77cda99387bbe7d296277)'s
explicit strategies with the original CGES port automata. Both tools supplied the responses directly.

Green nodes follow the equilibrium. Orange nodes show play after a deviation.
Solid arrows give prescribed moves and dashed arrows show unilateral deviations.
Read `aba` as `(a,b,a)` in agent order. PRALINE nodes list suspects after the game state.
CGES nodes retain their port automaton IDs, so two nodes can refer to the same game state.
Every orange leaf repeats `aaa` forever.

#### Payoff (1, 0, 0) — different responses at s3

```mermaid
flowchart LR
  subgraph P["PRALINE · solution 1"]
    direction TB
    P0["s0"] -->|"aaa"| P1["s1"]
    P1 -->|"aaa"| P1
    P0 -.->|"baa"| P2["s2 · A1"]
    P0 -.->|"aba / aab"| P3["s3 · A2, A3"]
    P3 -->|"aba"| P6["s6 · A2, A3"]
    P3 -.->|"aaa"| P4["s4 · A2"]
    P6 -->|"aab"| P8["s8 · A2, A3"]
    P6 -.->|"aaa"| P7["s7 · A3"]
  end
  subgraph C["CGES · port automaton"]
    direction TB
    C0["s0 · HS_0"] -->|"aaa"| C1["s1 · HS_1"]
    C1 -->|"aaa"| C2["s1 · HS_2"]
    C2 -->|"aaa"| C2
    C0 -.->|"aba / aab"| C3["s3 · GS_0"]
    C3 -->|"aaa"| C4["s4 · GS_3"]
    C3 -.->|"aba"| C6["s6 · GS_4"]
    C6 -->|"aab"| C8["s8 · GS_1"]
  end
  class P0,P1,C0,C1,C2 eq
  class P2,P3,P4,P6,P7,P8,C3,C4,C6,C8 off
  classDef eq fill:#dcfce7,stroke:#15803d,color:#123825
  classDef off fill:#ffedd5,stroke:#c2410c,color:#642509
```

Both strategies prescribe `aaa` to reach and stay at `s1`. If A2 or A3 switches to `b`,
both moves lead to `s3`. Neither strategy can tell which player deviated.

- **PRALINE** prescribes `aba` at `s3`, then `aab` at `s6` to reach `s8`.
  Only A2 can divert the first response to `s4`, where A2 loses.
  Only A3 can divert the second to `s7`, where A3 loses even though A2 wins.
- **[CGES](docs/multipunish/original-100.dot)** prescribes `aaa` at `GS_0` to reach `s4`.
  Only A2 can force `s6` instead. At `GS_4`, `aab` then takes play to `s8`.

Thus neither losing player can profit, even by changing several moves. In particular,
`s6` leaves **two suspects in PRALINE and only A2 in CGES** because the prescribed move at `s3` differs.

#### Payoff (0, 1, 1) — different destinations from s6

```mermaid
flowchart LR
  subgraph P["PRALINE · solution 3"]
    direction TB
    P0["s0"] -->|"aba"| P3["s3"]
    P0 -.->|"aaa"| P1["s1 · A2"]
    P3 -->|"bba"| P5["s5"]
    P5 -->|"aaa"| P5
    P3 -.->|"aba"| P6["s6 · A1"]
    P6 -->|"aab"| P8["s8 · A1"]
  end
  subgraph C["CGES · port automaton"]
    direction TB
    C0["s0 · HS_0"] -->|"aba"| C3["s3 · HS_1"]
    C3 -->|"bba"| C5["s5 · HS_2"]
    C5 -->|"aaa"| C9["s5 · HS_3"]
    C9 -->|"aaa"| C9
    C3 -.->|"aba"| C6["s6 · GS_1"]
    C6 -->|"aaa"| C7["s7 · GS_3"]
  end
  class P0,P3,P5,C0,C3,C5,C9 eq
  class P1,P6,P8,C6,C7 off
  classDef eq fill:#dcfce7,stroke:#15803d,color:#123825
  classDef off fill:#ffedd5,stroke:#c2410c,color:#642509
```

Both strategies prescribe `aba` then `bba` to reach `s5`, where A2 and A3 win.
At `s3`, A1 can switch to `a` and reach `s6`. PRALINE prescribes `aab` to reach `s8`.
The [CGES automaton](docs/multipunish/original.dot) prescribes `aaa` at `GS_1` to reach `s7`.
Only A3 controls the choice at `s6`. Neither continuation lets A1 reach `s1`, so both preserve Nash equilibrium.

<details>
<summary>How the strategies were extracted and drawn</summary>

The [game](data/models/multipunish.json) has nine states and 15 transitions.
A local adaptation of PRALINE's arena builder skipped undefined joint moves before adding edges.
The solver was unchanged. All labelled goal states are absorbing, so visiting a goal infinitely
often is equivalent here to eventually staying there.

We exported solutions 1 and 3 with PRALINE's strategy export option (3).
The diagrams start at `s0`, combine each recommendation and its subsequent state observation
into one edge, and translate `0/1` to `a/b`. Deviation labels come from the game transitions.
The PRALINE exports also cover opening deviations by players who already win
(A1 to `s2` and A2 to `s1`, respectively). The CGES automata shown here track deviations
by losing players. A winner already has payoff one.

</details>

#### Matching PRALINE with punishment queries

**One independent CGES query per payoff reproduces PRALINE's responses to every
unilateral deviation by a losing player in these examples.** Both equilibrium
paths and payoffs stay unchanged. Start each query from the original automaton
for that payoff with `cges --game data/models/multipunish.json --query results`.

| Payoff | Original punishment state | Change | Result |
| --- | --- | --- | --- |
| (1, 0, 0) | [GS_0 at s3](docs/multipunish/original-100.dot) | `aaa → aba` | [CGES output](docs/multipunish/punishment-100.dot) matches PRALINE solution 1 |
| (0, 1, 1) | [GS_1 at s6](docs/multipunish/original.dot) | `aaa → aab` | [CGES output](docs/multipunish/punishment.dot) matches PRALINE solution 3 |

IDs refer to the linked runs. Locate the state by its game state and incoming deviation
if numbering changes. If the requested move is already prescribed, that response already matches.

The diagrams overlay the two matching strategies. Each orange node shows the game state,
the **shared suspects** and the resulting CGES state ID. Bold borders mark the queried
game states. Dashed arrows show deviations. Repeated memory states at absorbing
destinations are merged and each leaf repeats `aaa` forever.

**(1, 0, 0) · PRALINE 1 and CGES after the query at s3**

```mermaid
flowchart TD
  H["s0"] -->|"aaa"| W["s1"]
  H -.->|"aba / aab"| Q["s3 · A2, A3 · GS_0"]
  Q -->|"aba"| B["s6 · A2, A3 · GS_6"]
  Q -.->|"aaa"| D["s4 · A2 · GS_7 / GS_9"]
  B -->|"aab"| E["s8 · A2, A3 · GS_2"]
  B -.->|"aaa"| F["s7 · A3 · GS_3 / GS_1"]
  classDef eq fill:#dcfce7,stroke:#15803d,color:#123825
  classDef off fill:#ffedd5,stroke:#c2410c,color:#642509
  class H,W eq
  class Q,B,D,E,F off
  style Q stroke-width:4px
```

Changing the recommendation at `s3` makes `s6` the prescribed successor.
Both suspects remain possible there. CGES also selects `aab` at `s6` without a second query.
The agreement extends to repeated deviations. A2 can divert play to `s4` and A3 to `s7`,
but each still loses on their own branch.

**(0, 1, 1) · PRALINE 3 and CGES after the query at s6**

```mermaid
flowchart LR
  H["s0"] -->|"aba"| J["s3"]
  J -->|"bba"| W["s5"]
  J -.->|"aba"| Q["s6 · A1 · GS_2"]
  Q -->|"aab"| E["s8 · A1 · GS_3"]
  classDef eq fill:#dcfce7,stroke:#15803d,color:#123825
  classDef off fill:#ffedd5,stroke:#c2410c,color:#642509
  class H,J,W eq
  class Q,E off
  style Q stroke-width:4px
```

After A1 deviates at `s3`, both strategies now reach `s8` instead of the original
CGES destination `s7`. A1 still cannot reach `s1`.

**Scope of the match.** We compared prescribed moves, observed successors and suspect sets
from `s0` under unilateral deviations by losing players. The full graphs still differ.
PRALINE also shows an opening deviation by the winner A1 to `s2` in solution 1
and by the winner A2 to `s1` in solution 3. Neither branch appears in these CGES outputs.

#### Equilibrium queries for both zero-payoff solutions

PRALINE solutions **2** and **5** both give `(0,0,0)` in
[Multipunish](data/models/multipunish.json). **The independent mode reproduced
solution 2. Cumulative mode also reproduced solution 5 by retaining earlier restrictions.**
See [the CLI walkthrough](#cumulative-queries-on-multipunish) to try it.

We selected `[A1:L,A2:L,A3:L]` with `GRAPH_SEARCH`. Our starting strategy played
`aab` at `s0`, then `aaa` at `s3` and stayed at `s4`. Both PRALINE strategies
open with `aba`. This matters even though both openings reach `s3` because switching
to `aaa` at the opening identifies A2 after `aba` and A3 after `aab`.

Each diagram shows the behavior shared by the indicated CGES result and PRALINE
from `s0`. Green marks equilibrium play. Dashed arrows show unilateral deviations,
orange nodes name the suspect, and solid arrows give the prescribed moves.
Each leaf repeats `aaa` forever. We merge memory states with identical absorbing behavior.

**Solution 2 · standard query at HS_0**

Request `aba` instead of `aab` at `s0` (option 2 in this run). The result keeps
`aaa` at `s3`. If the opening already uses `aba` and the path ends at `s4`,
check the punishment at `s6` before requesting any change.

```mermaid
flowchart LR
  H["s0"] -->|"aba"| J["s3"]
  H -.->|"aaa"| X["s1 · A2"]
  J -->|"aaa"| W["s4"]
  J -.->|"aba"| Y["s6 · A2"]
  Y -->|"aab"| Z["s8 · A2"]
  classDef eq fill:#dcfce7,stroke:#15803d,color:#123825
  classDef off fill:#ffedd5,stroke:#c2410c,color:#642509
  class H,J,W eq
  class X,Y,Z off
```

Only A2 can change the outcome unilaterally on this path. At the opening A2 reaches
`s1`, where only A1 wins. At `s3` A2 can reach `s6`, but A3 then chooses `b`
and sends play to `s8`. Neither deviation gives A2 `s5` or `s7`.

**Solution 5 · cumulative equilibrium queries**

```mermaid
flowchart LR
  H["s0"] -->|"aba"| J["s3"]
  H -.->|"aaa"| X["s1 · A2"]
  J -->|"aba"| K["s6"]
  J -.->|"aaa"| Y["s4 · A2"]
  J -.->|"bba"| Z["s5 · A1"]
  K -->|"aab"| W["s8"]
  K -.->|"aaa"| V["s7 · A3"]
  classDef eq fill:#dcfce7,stroke:#15803d,color:#123825
  classDef off fill:#ffedd5,stroke:#c2410c,color:#642509
  class H,J,K,W eq
  class X,Y,Z,V off
```

Here `s6` moves from punishment to equilibrium play. A1 can reach `s5` but needs
`s1`. A2 can reach `s1` or `s4` but needs `s5` or `s7`. A3 can reach `s7`
but needs `s2` or `s5`. All destinations are absorbing, so no further unilateral
move can improve the deviator's payoff.

**Why one request at s3 did not suffice.** The standard [query session](src/main/java/com/cges/QuerySession.java)
starts every query from the original solution. A [run graph restriction](src/main/java/com/cges/graph/RunGraph.java)
applies to one internal run state. Two run states can represent `s3` with different
Büchi automaton states. In the standard run, requesting `aba` at `HS_1` allowed the
solver to use the other copy and still play `aaa` at `s3`.

With `--cumulative`, CGES reuses each successful result and retains the restrictions by run state.
The following example starts with `aab`. Skip step 1 if CGES already chose `aba`.

| Step | Restriction added | Equilibrium path after solving |
| --- | --- | --- |
| 1 | Require `aba` at `s0` | `s0 → s3 → s4` (solution 2) |
| 2 | Require `aba` at the current copy of `s3` | `s0 → s3 → s4` via the other copy |
| 3 | Require `aba` at that second copy too | `s0 → s3 → s6 → s8` (solution 5) |

Both copies appeared as `HS_1` in their respective exports. The final solver chose
`aab` at `s6` without another query. This experiment establishes that the two
strategies can be recovered with accumulated constraints. It does not rule out
a different initial solution or solver choice yielding solution 5 directly.

### EVE and CGES on Multipunish

Both tools found the same sequence of game states on each equilibrium
path. The diagrams compare how a strategy can respond when a losing
player tries to change that outcome.

**Left — [EVE](https://github.com/eve-mas/eve-parity/tree/7a245c3b24969729787ed672f4a9b8c872ec823d/eve-py/src) witness with reconstructed punishments.**
EVE checked punishment regions and returned a witness graph. We added
one possible set of responses consistent with its joint-action history
semantics. **Right — CGES port automaton.** The responses come directly
from the original CGES output.

Read moves in `(A1, A2, A3)` order. Green shows equilibrium behavior.
Dashed orange arrows mark deviations by a losing player. Solid orange
arrows show the responses. On the left, a label such as `s6 · A2` means
that the strategy remembers A2 deviated. The diagrams omit moves to
the extra sink described below, where every player loses.

#### Payoff (0, 1, 1) — two ways to reach s3

![After A1 deviates at s3, the reconstructed response leads through s6 to s8. CGES takes s6 to s7.](docs/multipunish/eve/011.svg)

Both paths visit `s0 → s3 → s5` and stay at `s5`, satisfying A2 and A3.
The [left diagram](docs/multipunish/eve/011.dot) retains both opening
moves from EVE's witness, `(a,b,a)` and `(a,a,b)`. The
[CGES automaton](docs/multipunish/original.dot) selects `(a,b,a)`.

At `s3`, A1 can change the prescribed `(b,b,a)` to `(a,b,a)`, reaching
`s6`. Our reconstruction chooses `(a,a,b)` there and reaches `s8`.
CGES chooses `(a,a,a)` and reaches `s7`. Both destinations are absorbing.
A1 cannot satisfy `F G s1` in either case.

#### Payoff (1, 0, 0) — two possible deviators

![The reconstruction distinguishes A2 and A3 at s3 and s6. CGES uses one response at s3 for both suspects.](docs/multipunish/eve/100.svg)

Both paths use `(a,a,a)` to reach `s1` and stay there. Only A1 wins.
EVE's witness also contains the two moves to `s3`, outside the selected
lasso. The [left diagram](docs/multipunish/eve/100.dot) separates those
moves by deviator and adds the following continuations.

| Opening deviation | Reconstructed response at `s3` | What happens at `s6`? |
| --- | --- | --- |
| A2 plays `b`, giving `(a,b,a)` | `(a,a,a)` leads to `s4`. A2 can deviate again with `(a,b,a)` to reach `s6`. | `(a,a,b)` leads to `s8`. A2 reaches neither `s5` nor `s7`. |
| A3 plays `b`, giving `(a,a,b)` | `(a,b,a)` leads to `s6`. | `(a,a,a)` leads to `s7`. If A3 switches to `b`, play reaches `s8`. Neither outcome gives A3 `s2` or `s5`. |

The [CGES automaton](docs/multipunish/original-100.dot) observes the
same state history `s0 → s3` after either opening deviation. At `GS_0`
it prescribes `(a,a,a)` for both suspects. Only A2 can then force `s6`,
where `GS_4` prescribes `(a,a,b)` to reach `s8`. Both strategies keep
each unilateral deviator's payoff at zero, even if the player deviates
again.

<details>
<summary>Model translation and witness extraction</summary>

The EVE runs used the default perfect-recall E-Nash mode and the same
individual objectives. The global properties [`F G s5`](docs/multipunish/eve/011.rml)
and [`F G s1`](docs/multipunish/eve/100.rml) select the two outcomes.
All 15 original transitions were checked. EVE required a successor for
every combination of enabled actions, so the translation sends missing
combinations to an absorbing state where all three agents lose. Neither
lasso uses this state. The comparison concerns these witnesses and does
not establish full equivalence of the two game models.

Unmodified EVE returned YES in both runs. To extract the lassos locally,
we corrected a vertex lookup in `find_prefix` to use vertex names consistently.
The diagrams extend EVE's `E_sigma` and show the original CGES automata with
shortened state labels. Repeated game states on the right can represent
different automaton states.

</details>

## Automated market making

Can a liquidity provider meet its objective while an arbitrageur repeatedly profits from price gaps? In the [AMM v6 model](data/models/amm-lvr-arb-gap-game-modular.json), **yes**. CGES also finds an equilibrium in which the arbitrageur cannot sustain those opportunities.

This is a qualitative model of exposure to loss-versus-rebalancing (LVR). It tracks a price gap at levels 0, 1 and 2. It does not calculate trading revenue, option prices or monetary losses. The external market acts as a strategic agent, so the results depend on how it responds to deviations.

### Agents and objectives

The liquidity provider (`LP`) chooses a low or high fee and a delta or option hedge. The market (`Mkt`) chooses `up`, `down` or `calm`. The arbitrageur (`Arb`) chooses `snipe` or `wait`. Together they have 24 joint moves per state, giving 1,752 transitions across 73 reachable states.

Let `E = snipe & ((fee_noise & gap1) | (!fee_noise & gap2))` denote a successful arbitrage. The low fee sets `fee_noise`, and the option hedge sets `premium`. Level 2 carries both gap labels. Thus a low fee allows success at either positive gap, while a high fee requires level 2.

| Agent | LTL goal, simplified on reachable states | Interpretation |
| --- | --- | --- |
| Arb | `GF E` | Succeed infinitely often. A single profitable deviation is insufficient. |
| LP | `GF fee_noise ∧ FG (premium → (E ∧ ¬fee_noise)) ∧ FG ¬(snipe ∧ fee_noise ∧ gap2)` | Use low fees infinitely often. Eventually, every option premium must coincide with successful high-fee arbitrage, and low-fee sniping at level 2 must cease. |
| Mkt | `GF up_move ∧ GF down_move` | Produce both upward and downward moves infinitely often. |

### Two equilibrium payoffs

CGES tested all eight Boolean assignments and [found two feasible payoffs](docs/amm-v6/payoffs.txt). **Payoffs use (Arb, LP, Mkt). Edge labels use (LP, Mkt, Arb).** The diagrams show one strategy per payoff. Blue nodes follow the equilibrium path, orange nodes implement punishment, and dashed edges show deviations. The linked DOT files retain the full internal labels.

#### (0, 1, 1) — Deterring repeated arbitrage

The loop `HS_3 → HS_4 → HS_3` alternates fees and market directions at gap level 2. Why would Arb wait? A switch to `snipe` can succeed immediately, but Mkt then plays `calm` and LP uses high fees. The punishment eventually stays at gap level 1, where even repeated sniping fails. No reachable cycle contains a successful arbitrage. LP and Mkt already achieve their goals on the equilibrium path.

![Port automaton with a two-state equilibrium loop and eight punishment states](docs/amm-v6/011.svg)

[Original DOT for (0, 1, 1)](docs/amm-v6/011.dot)

#### (1, 1, 1) — Allowing repeated arbitrage

The cycle `HS_1 → HS_2 → HS_3 → HS_1` visits gap levels 0, 1 and 2. Arb waits twice and succeeds at level 2 under a high fee. LP returns to a low fee at level 0, and both market directions recur. All three agents win, so none can improve its Boolean payoff by deviating.

![Port automaton with one initial state and a three-state cycle in which all agents win](docs/amm-v6/111.svg)

[Original DOT for (1, 1, 1)](docs/amm-v6/111.dot)

### Reproduce the AMM queries

```bash
cges --game data/models/amm-lvr-arb-gap-game-modular.json --query amm-results
```

Use `next` to advance to another payoff. Enter a state ID and choose the number shown for the desired move. These independent trials came from separate runs. Check the payoff, state label and available moves in your session because CGES can return different witnesses and renumber states.

The purple outline marks the queried state and the purple arrow marks its prescribed move. Read each move in the order **LP, Mkt, Arb**. Click a diagram to enlarge it.

#### Equilibrium query — Can LP start with an option hedge?

**Yes, at payoff (1, 1, 1).** At `HS_0`, LP switches from `low_delta` to `low_option` while Mkt and Arb keep `up` and `wait`. The premium occurs in the finite prefix, so it does not violate LP's eventual condition.

| Before · [DOT](docs/amm-v6/equilibrium-before.dot) | After · [DOT](docs/amm-v6/equilibrium-after.dot) |
| --- | --- |
| [![Original port automaton with low_delta at HS_0](docs/amm-v6/equilibrium-before.svg)](docs/amm-v6/equilibrium-before.svg) | [![Recomputed port automaton with low_option at HS_0](docs/amm-v6/equilibrium-after.svg)](docs/amm-v6/equilibrium-after.svg) |

**Why the Nash payoff stays (1, 1, 1).** In the new loop `HS_3 → HS_4 → HS_3`, Arb succeeds at gap 2 under a high fee and waits at gap 1 under a low fee. LP therefore offers low fees infinitely often, never faces low-fee sniping on the loop and pays no further option premium. Mkt alternates up and down. All three agents achieve their LTL goals, so no unilateral change of strategy can improve any agent's Boolean payoff.

**Economic interpretation.** LP can use an option at entry and then switch to delta hedging. The recomputed strategy also changes the trading rhythm. In the original three-step loop, Arb tries twice and succeeds once, on the calm step. In the new two-step loop, Arb tries once and succeeds on the down step. Successful arbitrage thus occurs every two rounds instead of every three. The same Boolean payoff can mask a change in exposure frequency. The model cannot tell whether the initial premium is worth paying in monetary terms.

#### Punishment query — Can the market move up during punishment?

**Yes, at payoff (0, 1, 1).** Follow the state labelled `high_delta, down_g2, snipe`. Its display ID changes from `GS_1` to `GS_2` when CGES recomputes the strategy. The new proposal changes both the market action and the arbitrageur's prescribed action.

**Before** · `GS_1` prescribes `(high_delta, calm, snipe)` · [DOT](docs/amm-v6/punishment-before.dot)

[![Original punishment automaton with the calm proposal at GS_1](docs/amm-v6/punishment-before.svg)](docs/amm-v6/punishment-before.svg)

**After** · `GS_2` prescribes `(high_delta, up, wait)` · [DOT](docs/amm-v6/punishment-after.dot)

[![Recomputed punishment automaton with the up proposal at GS_2](docs/amm-v6/punishment-after.svg)](docs/amm-v6/punishment-after.svg)

**Why the Nash payoff stays (0, 1, 1).** Both diagrams have the same equilibrium loop `HS_3 → HS_4 → HS_3`. Arb waits, LP alternates high and low fees with delta hedging, and Mkt moves in both directions. LP and Mkt already win. Only Arb could improve, and doing so requires infinitely many successes (`GF E`). We must therefore check both of Arb's actions at every punishment state, even if Arb repeatedly ignores the prescribed move.

Before the query, the only punishment states on cycles are `GS_7` and `GS_9`, both at gap 1 under a high fee. After the query, the corresponding states are `GS_21` and `GS_23`. The new automaton also has a self-loop at `GS_14`, where Arb waits. None of these cycles contains a success. In a finite graph, infinitely many successes would require some successful state to recur on a cycle. Thus no unilateral strategy can raise Arb's payoff to 1.

**Economic interpretation.** After a successful snipe at gap 2, the original response immediately pairs a high fee with a calm market. The revised response allows an upward move. At `GS_2`, waiting leads to `GS_26` and sniping leads to `GS_24`. Both give gap 1 under a high fee, so even an immediate retry fails. LP then offers a low fee with an option hedge at gap 2. Arb can wait at `GS_14` or take one more opportunity at `GS_1` in the new diagram. Taking it leads through gap 0 to the high-fee, gap-1 region. The revised response tolerates an extra successful trade while still preventing repeated exploitation. This conclusion depends on Mkt following its modeled strategy.

A successful [contrastive query](#contrastive-questions) can also avoid the queried state entirely. Inspect the returned automaton before concluding that a policy actually occurs.

#### Results of 575 independent AMM queries

**All 575 queries returned a Nash equilibrium with the original payoff.** We used one starting port automaton per payoff and tested all 23 alternatives to the prescribed joint move at each of their 25 states. Every query started from the corresponding original solution. This covers those two automata exhaustively. Other runs can produce different starting strategies and state counts.

| Payoff (Arb, LP, Mkt) | Query | States | Tested | Succeeded | Failed | Game state present | Game state absent |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (0, 1, 1) | Equilibrium | 5 | 115 | 115 | 0 | 51 | 64 |
| (0, 1, 1) | Punishment | 16 | 368 | 368 | 0 | 232 | 136 |
| (1, 1, 1) | Equilibrium | 4 | 92 | 92 | 0 | 25 | 67 |
| **Total** | | **25** | **575** | **575** | **0** | **308** | **267** |

[All 575 results (CSV)](docs/amm-v6/independent-results.csv) · Starting automata in DOT format for [(0, 1, 1)](docs/amm-v6/independent-011.dot) and [(1, 1, 1)](docs/amm-v6/independent-111.dot). The all-winning profile had no punishment states because no player could improve.

**Why could every restriction be satisfied?** An independent query fixes one move if the queried internal state is reached. CGES can change the rest of the equilibrium path and the responses to deviations. The results show two ways this flexibility matters.

- **Change the continuation.** The initial state cannot be skipped. In all 46 queries at `HS_0`, the returned automaton prescribed the requested opening move. The goals concern recurring or eventual behavior, so a one-off premium or a single successful trade need not change the payoff. CGES found a compatible continuation for every opening tested.
- **Avoid the situation.** In 267 results (46.4%), the queried concurrent-game state disappeared from the entire automaton, including its punishment branches. The other 308 results contain the same game-state label somewhere. Different internal states can share that label, so this count alone cannot establish that the queried internal state survived or that the requested move was played.

##### Did the same internal state prescribe the requested move?

**Yes in 281 of 308 cases (91.2%).** We inspected the original DOT outputs of all 308 queries in which the concurrent-game state remained. In the other 27, the same market situation appeared with different internal memory. No surviving queried state prescribed a different move.

| Payoff | Query | Game state present | Same internal state and requested move | Same internal state but different move | Only other internal states |
| --- | --- | ---: | ---: | ---: | ---: |
| (0, 1, 1) | Equilibrium | 51 | 24 | 0 | 27 |
| (0, 1, 1) | Punishment | 232 | 232 | 0 | 0 |
| (1, 1, 1) | Equilibrium | 25 | 25 | 0 | 0 |
| **Total** | | **308** | **281** | **0** | **27** |

[Results for all 308 queries (CSV)](docs/amm-v6/internal-state-results.csv). Each row references the output filename in the 575-query table. A blank new ID means the queried internal state was absent.

**How we checked identity.** We matched full node labels within the same type of state, then compared the prescribed edge (`penwidth=2`) with the requested joint move. We checked label uniqueness separately in CGES for this model and these payoffs.

- For equilibrium states, the history and NBA state distinguished all 337 reachable run-graph states at (0, 1, 1) and all 409 at (1, 1, 1).
- For punishment states, DOT omits the DPA state. At (0, 1, 1), the game state, suspect set and priority already distinguished all 192 reachable Eve states in the parity game. This shortcut requires a fresh check for other models.

##### Same market state, different NBA memory

In independent query 393 at payoff **(0, 1, 1)**, we asked for `(high_delta, calm, wait)` at the original `HS_1`. CGES found another equilibrium that reaches the same market situation with different memory. The purple nodes show why the requested move does not appear there.

| At the node displayed as `HS_1` | Before | After |
| --- | --- | --- |
| Concurrent-game state | `high_delta, down_g0, snipe` | `high_delta, down_g0, snipe` |
| NBA memory | Formula tracking the remaining objective | Round-robin monitor at index 0, waiting for `Fp0` |
| Prescribed move (LP, Mkt, Arb) | `high_delta, up, wait` | `low_delta, down, wait` |

Read each node from top to bottom as its display ID, market state and **prescribed move**. Solid arrows follow that move. On dashed arrows only Arb switches between `wait` and `snipe`. Blue and purple nodes form the equilibrium path. Orange nodes show punishment responses.

**Before the query** · [Original DOT](docs/amm-v6/independent-011.dot)

[![Original port automaton with the formula state at HS_1 prescribing high_delta, up, wait](docs/amm-v6/memory-393-before.svg)](docs/amm-v6/memory-393-before.svg)

**After the query** · [Returned DOT](docs/amm-v6/solution-1-393.dot)

[![Returned port automaton with the round-robin state at HS_1 prescribing low_delta, down, wait](docs/amm-v6/memory-393-after.svg)](docs/amm-v6/memory-393-after.svg)

**Why the internal state changes.** Both paths start at the same `HS_0` and take `(high_delta, down, snipe)`. This gives the same market state and residual agent goals. The [run graph](src/main/java/com/cges/graph/RunGraph.java) pairs each safe history transition with every NBA transition enabled by the current state's labels. The nondeterministic Büchi automaton (NBA) can therefore follow two different transitions on this same opening. The original run stays in the formula state. The new run has already entered the monitor that checks recurring obligations in turn.

The query constrains the original pair of history state and NBA state. The new accepting run avoids that pair, even though CGES gives its second node the same display ID. In the new loop `HS_3 → HS_4 → HS_3`, LP keeps fees low, Mkt alternates directions and Arb waits. The strategy preserves the payoff without requiring a calm market at this point.

**Economic interpretation.** A liquidity provider can change its opening fee or hedge while preserving the modeled long-run objectives if the other strategies adjust as well. At (0, 1, 1), a response can allow isolated profitable trades as long as Arb cannot force infinitely many. At (1, 1, 1), the frequency of profitable trades can change while all three agents still win. Equal Boolean payoffs say nothing about equal fee income, hedging costs or monetary losses.

**Comparison with cumulative queries.** Independent trials ask whether each change is feasible on its own. Cumulative queries ask whether a new change is compatible with earlier commitments. In the separate session below, the fixed opening makes a particular deviation response unavoidable. Step 4 would let Arb profit repeatedly by deviating, while step 7 would make repeated arbitrage part of the prescribed path. The two rejections show why individually feasible choices cannot be assumed to work together. The sessions used different starting automata, so state IDs are local to each run.

#### When the concurrent-game state disappears

Two of the 267 cases started from the **same equilibrium at (0, 1, 1)**. Each query was independent. We checked every equilibrium and punishment node in each returned automaton. In both cases the entire queried game-state tuple disappeared, even when a node reused the old display ID. The state remains in the underlying game.

**Before both queries** · [Original DOT](docs/amm-v6/independent-011.dot)

Purple marks the two original targets. In each result, green marks the situation reached instead. The middle line of each node gives the game state and the bottom line gives the prescribed move in LP, Mkt, Arb order. Solid arrows follow that move. Dashed arrows switch Arb's action.

[![Shared port automaton highlighting equilibrium state HS_1 and punishment state GS_6](docs/amm-v6/removal-before.svg)](docs/amm-v6/removal-before.svg)

##### Equilibrium query 392 — A different opening

At `HS_1` (`high_delta, down_g0, snipe`), the query asked to replace `(high_delta, up, wait)` with `(high_delta, calm, snipe)`.

**After query 392** · [Returned DOT](docs/amm-v6/solution-1-392.dot)

[![New opening from HS_0 reaches low_delta, up_g0, wait at HS_1](docs/amm-v6/removal-392.svg)](docs/amm-v6/removal-392.svg)

**Why the state disappears.** Follow the first solid arrow from `HS_0`. The opening changes from `(high_delta, down, snipe)` to `(low_delta, up, wait)`. The new `HS_1` therefore records `low_delta, up_g0, wait`. Even if Arb snipes immediately, the dashed arrow leads to `GS_13` with a low fee and an upward move. No later branch recreates the original tuple.

**Economic interpretation.** The original opening includes an unsuccessful arbitrage attempt at gap 0. In the alternative, LP starts with a low fee and Arb waits. LP also keeps fees low throughout the new equilibrium loop. The model thus permits a low-fee path with deterrence, provided the response to deviations still prevents recurring arbitrage. The requested calm-market response is never needed at the original state.

##### Punishment query 348 — A different hedge after deviation

At `GS_6` (`high_option, up_g2, snipe`), the query asked to replace `(high_option, calm, wait)` with `(high_delta, down, snipe)`.

**After query 348** · [Returned DOT](docs/amm-v6/solution-1-348.dot)

[![Unchanged equilibrium path and revised punishment branch reaching GS_13 with a delta hedge](docs/amm-v6/removal-348.svg)](docs/amm-v6/removal-348.svg)

**Why the state disappears.** The equilibrium path stays unchanged. Follow Arb's dashed deviation at `HS_1`, then two solid arrows. The original path is `HS_1 → GS_21 → GS_3 → GS_6`. The new path is `HS_1 → GS_20 → GS_4 → GS_13`. At the last step LP switches from an option to a delta hedge. The alternative route through the waiting loop also uses delta hedging at `GS_22`. Both routes now reach `high_delta, up_g2, snipe` when Arb acts. The new node named `GS_6` records a calm market instead.

**Economic interpretation.** On this branch LP avoids the option premium on the upward move. The high fee and gap 2 still allow a successful trade. After that trade, either Arb action leads from `GS_13` to a high fee at gap 1, where sniping fails. The change affects contingent hedging costs without changing the modeled equilibrium outcome. The model does not price the hedge.

**Why both answers preserve the payoff.** In both equilibrium loops Arb waits, low fees recur, LP uses delta hedging and Mkt moves both up and down. LP and Mkt already win. Checking all cycles, including dashed edges, shows that none contains a successful snipe. Arb therefore cannot obtain infinitely many successes by deviating. Each query constrains the move only if its target is reached, so avoiding that target satisfies the restriction.

#### Two unsuccessful cumulative AMM queries

Both failures below occurred at **(0, 1, 1)** in one session. Run the command above with `--cumulative`. Each row uses the latest successful automaton. A failed query leaves it unchanged. These results depend on the earlier restrictions. They do not establish that either move fails in isolation.

| Step | State in this run | Requested move (LP, Mkt, Arb) | Result |
| --- | --- | --- | --- |
| 1 | `HS_0` (initial) | `low_option, up, wait` | Accepted |
| 2 | `HS_1` (after step 1's move) | `low_delta, up, wait` | Accepted |
| 3 | `GS_6` (Arb snipes instead of waiting at `HS_1`) | `low_delta, up, wait` | Accepted |
| 4 | `GS_11` (Arb snipes again after step 3) | `low_delta, up, wait` | **Rejected — punishment** |
| 5 | `HS_2` (equilibrium successor of `HS_1`) | `low_delta, up, snipe` | Accepted |
| 6 | `HS_3` (gap 2 after step 5) | `low_delta, up, snipe` | Accepted |
| 7 | `HS_4` (gap 1 after step 6) | `low_delta, up, snipe` | **Rejected — equilibrium** |

CGES reported `No equilibrium for this payoff under the restriction` twice. See the [session results](docs/amm-v6/cumulative-results.txt). Follow the edges when reproducing the queries. Two internal states can display the same economic situation.

**Step 4 — Can LP keep the fee low and rely on Arb to wait?** In the [automaton before rejection](docs/amm-v6/before-step-4.dot), step 3's state is now `GS_15`. The dashed path `HS_1 → GS_15 → GS_11` is available to Arb alone. Both punishment states display `low_delta, up_g1, snipe`, with different internal memory. At `GS_11` the existing high fee makes a retry at gap 1 unprofitable in the model. The requested low fee would let Arb keep choosing `snipe` despite the proposed `wait`. A low-fee snipe at gap 1 leaves the next gap at 1, so Arb can repeat the successful trade indefinitely and improve from 0 to 1. The fixed prefix and step 3 prevent CGES from avoiding this response. Economically, a temporary fee concession can be compatible with deterrence, but renewing it after every retry removes the incentive to stop.

**Step 7 — Can the equilibrium itself keep prescribing the same trade?** In the [automaton before rejection](docs/amm-v6/before-step-7.dot), the prescribed trades at `HS_2` and `HS_3` succeed at gaps 2 and 1 respectively. At `HS_4` the current move switches to `high_delta, up, snipe`. Raising the fee breaks the streak because a gap of 1 no longer suffices. Requiring `low_delta, up, snipe` again would reproduce the same gap-1 situation on the forced path. Arb would succeed forever and Mkt would never move down again. Both outcomes contradict the target payoff. Economically, the model tolerates a finite burst of arbitrage, but this recurring low-fee policy sustains the opportunity even when everyone follows the strategy.

#### A punishment state disappears and returns

**Does CGES remember a requested move while its state is absent?** Yes. In a separate AMM run with payoff **(0, 1, 1)**, two successful cumulative punishment queries removed a state and brought it back with the first requested move. Purple marks the same internal state before and after its absence. Green marks the second query target. Each node shows its ID, game state and **prescribed move** in LP, Mkt, Arb order. Dashed arrows switch Arb's action.

| Stage | Query on the current automaton | Where the first target appears | Its prescribed move |
| --- | --- | --- | --- |
| Initial | None | `GS_9` | `(high_option, calm, snipe)` |
| Q1 | At `GS_9` request `(high_delta, down, snipe)` | Absent from all branches | No reachable prescription |
| Q2 | At `GS_1` request `(high_option, calm, snipe)` | `GS_10` | **`(high_delta, down, snipe)`** |

**Initial automaton** · [DOT](docs/amm-v6/return-0.dot)

[![Initial port automaton with the first target highlighted at GS_9](docs/amm-v6/return-0.svg)](docs/amm-v6/return-0.svg)

Follow the dashed edge from `HS_0` when Arb waits instead of sniping, then the solid edge from `GS_15`. LP chooses an option hedge at a high fee. The resulting state `GS_9` records `high_option, calm_g1, wait`. Q1 asks what should happen **next** at that state.

**After Q1 — the first target disappears** · [DOT](docs/amm-v6/return-1.dot)

[![Intermediate automaton with the first target absent and the second target GS_1 highlighted](docs/amm-v6/return-1.svg)](docs/amm-v6/return-1.svg)

The same opening deviation now leads through `GS_16` to `GS_1`. LP uses delta hedging instead, so the state records `high_delta, calm_g1, wait`. No node has the original game-state tuple. Q1 remains in the restricted parity game even though its target is unreachable in this port automaton.

**After Q2 — the first target returns** · [DOT](docs/amm-v6/return-2.dot)

[![Final automaton showing the original internal state at GS_10 with the move requested in Q1](docs/amm-v6/return-2.svg)](docs/amm-v6/return-2.svg)

Q2 replaces the proposed `(high_delta, calm, wait)` at the intermediate `GS_1`. The recomputed response follows `HS_0 → GS_31 → GS_10`. Option hedging returns, and the original state now prescribes Q1's move on the solid edge to `GS_29`. Q2's own target disappears. Each restriction applies whenever its internal state is reached.

**How we verified the return.** A local search driver tried pairs of moves using CGES's cumulative restriction and solving routines with the payoff fixed to (0, 1, 1). It compared the original and returned [PriorityState](src/main/java/com/cges/parity/PriorityState.java) objects using Java equality, including the suspect-game state, DPA memory and priority. It also checked the returned strategy's move against Q1. To try these queries interactively, add `--cumulative` to the AMM command above and keep both queries in one session. CGES may select different witnesses, so follow the state labels and paths in your own output.

**Economic interpretation and Nash incentives.** The response to the opening deviation switches from option to delta hedging and back. Once the option-hedged situation returns, Q1 requires a switch to delta hedging with a downward market move and a proposed snipe. The fee remains high at gap 1, so that attempt fails. All three equilibrium loops alternate fees and market directions while Arb waits. LP and Mkt win, and no reachable cycle, including the deviation edges, contains successful arbitrage. Arb cannot improve by deviating repeatedly.

#### An equilibrium state disappears and returns

Two cumulative **equilibrium** queries at payoff **(1, 1, 1)** bring back the original run-graph state with the move requested in Q1. The display ID `HS_2` appears in all three diagrams. Follow the middle line of the node to see which game state it represents. The bottom line is the prescribed **next** move in LP, Mkt, Arb order.

| Stage | Move prescribed at `HS_1` | Game state displayed at `HS_2` | Move prescribed at `HS_2` |
| --- | --- | --- | --- |
| Initial | `high_delta, down, snipe` | `high_delta, down_g1, snipe` | `high_delta, calm, snipe` |
| After Q1 | `high_delta, down, wait` | `high_delta, down_g1, wait` | `high_delta, calm, snipe` |
| After Q2 | **`high_delta, down, snipe`** | `high_delta, down_g1, snipe` | **`high_option, calm, snipe`** |

**Initial equilibrium** · [DOT](docs/amm-v6/eq-return-0.dot)

[![Initial equilibrium with the purple Q1 target at gap 1 after a snipe](docs/amm-v6/eq-return-0.svg)](docs/amm-v6/eq-return-0.svg)

**Q1 at the original `HS_2`** requests `(high_option, calm, snipe)`. CGES changes the preceding move at `HS_1` so that Arb waits. The original tuple `high_delta, down_g1, snipe` disappears from the whole automaton. The grey node below has a different history state, so Q1 does not constrain its move.

**After Q1** · [DOT](docs/amm-v6/eq-return-1.dot)

[![Intermediate equilibrium with the green Q2 target at HS_1 and a wait instead of a snipe at HS_2](docs/amm-v6/eq-return-1.svg)](docs/amm-v6/eq-return-1.svg)

**Q2 at the intermediate `HS_1`** requests `(high_delta, down, snipe)`. This restores the original approach to the purple state. CGES retains Q1 even while its target is absent. On return, the outgoing move at `HS_2` uses the option hedge requested in Q1. Both restrictions now apply on every traversal of the loop.

**After Q2** · [DOT](docs/amm-v6/eq-return-2.dot)

[![Final equilibrium with Q2 applied at HS_1 and the returning HS_2 prescribing high_option, calm, snipe](docs/amm-v6/eq-return-2.svg)](docs/amm-v6/eq-return-2.svg)

**Why the payoff stays the same.** At gap 1 a high fee prevents a successful snipe, so switching between waiting and trying there does not change Arb's recurring success at gap 2. In the final loop LP pays an option premium precisely on the successful high-fee trade at gap 2. LP still returns to a low fee at gap 0, and Mkt still moves both up and down infinitely often. All three agents meet their Boolean goals, so none can improve by deviating. The hedge changes the premium exposure even though the payoff is unchanged.

**Verification.** A local search driver used CGES's cumulative solver with the payoff fixed to (1, 1, 1). It tried moves only at equilibrium nodes, checked that the original game state was absent after Q1, then compared the original and final [RunState](src/main/java/com/cges/graph/RunGraph.java) by Java equality, including both the history and NBA state. It also checked the prescribed move against Q1. For an interactive run, use `--cumulative` and issue Q1 and Q2 in the same session. The solver may choose another initial equilibrium, so check the state labels before using these IDs.

#### An equilibrium query brings back a punishment state

At payoff **(0, 1, 1)**, a punishment query removed the state `low_option, calm_g0, wait` from the entire port automaton. A cumulative equilibrium query then changed the opening move. This made the same internal punishment state reachable again, with the move requested in Q1.

| Stage | Equilibrium opening at `HS_0` | Punishment target | Prescribed response there |
| --- | --- | --- | --- |
| Initial | `high_delta, down, snipe` | `GS_2` | `low_delta, down, wait` |
| After Q1 | `high_delta, down, snipe` | Absent | Restriction retained |
| After Q2 | **`high_delta, calm, snipe`** | `GS_34` | **`high_delta, calm, snipe`** |

Purple marks Q1's target and green marks Q2's target. Each node shows its ID, game state and prescribed move in LP, Mkt, Arb order. A solid arrow follows the prescription. A dashed arrow switches only Arb's action. Click a diagram to enlarge it.

**Initial automaton** · [DOT](docs/amm-v6/mixed-return-0.dot)

[![Initial automaton with the punishment target GS_2 in purple](docs/amm-v6/mixed-return-0.svg)](docs/amm-v6/mixed-return-0.svg)

The path `HS_0 → HS_1 → GS_28 → GS_35 → GS_2` reaches the target. **Q1 (punishment)** requests `(high_delta, calm, snipe)` at `GS_2`, replacing `(low_delta, down, wait)`.

**After Q1** · [DOT](docs/amm-v6/mixed-return-1.dot)

[![Intermediate automaton without the original game state, highlighting the next query at HS_0](docs/amm-v6/mixed-return-1.svg)](docs/amm-v6/mixed-return-1.svg)

The equilibrium path stays the same, but the response to a snipe at `HS_1` changes. It now leads to `GS_23`, which prescribes `(low_delta, down, wait)`. Neither this branch nor any other reaches `low_option, calm_g0, wait`. The restriction remains in the parity game.

**Q2 (equilibrium)** requests `(high_delta, calm, snipe)` at the intermediate `HS_0`. This changes only the market component of the opening, from down to calm. The two requests happen to name the same joint move. Q2 constrains only the initial run-graph state, while Q1 governs the punishment response.

**After Q2** · [DOT](docs/amm-v6/mixed-return-2.dot)

[![Final automaton with two dashed edges from HS_0 via GS_51 to the returning purple GS_34](docs/amm-v6/mixed-return-2.svg)](docs/amm-v6/mixed-return-2.svg)

| From | Action taken | To |
| --- | --- | --- |
| `HS_0` | Arb waits instead of sniping | `GS_51` |
| `GS_51` | Arb waits again while LP chooses a low fee and an option hedge | `GS_34` |
| `GS_34` | All follow Q1's prescribed `(high_delta, calm, snipe)` | `GS_27` |

**Economic interpretation.** A calmer opening changes which contingency the agents must plan for. After two waits, LP switches from the low-fee option hedge to a high-fee delta hedge. The proposed snipe at gap 0 fails. In all three automata, the equilibrium loop alternates fees and market directions while Arb waits. LP and Mkt meet their goals. No reachable cycle, including deviation edges, contains a successful snipe, so Arb cannot improve its Boolean payoff.

**Verification and reproducibility.** A local CGES search driver fixed the payoff at (0, 1, 1) and tried punishment queries followed by equilibrium queries on the restricted result. To explore different winning strategies, the driver shuffled vertex numbering before each Oink solve using a Java random generator seeded with 20. This preserves edges, owners and priorities. The driver checked absence across both parts of the intermediate automaton, then used [PriorityState equality](src/main/java/com/cges/parity/PriorityState.java) to compare the suspect-game state, DPA memory and priority of `GS_2` and `GS_34`. It also checked the returned move against Q1. The standard `--cumulative` command may select different strategies and IDs. The linked DOT files record this run.

#### An equilibrium state returns after a punishment query

**A return is possible, but the punishment query does not force it.** In a local CGES run at payoff **(0, 1, 1)**, we varied how the solver breaks ties between equally short paths. After the second cumulative query, CGES selected an equilibrium that visits the original run-graph state and prescribes the move requested in Q1. The default search we tested did not produce this return.

| Stage | Opening at `HS_0` | Situation at `HS_1` | Move prescribed at `HS_1` |
| --- | --- | --- | --- |
| Initial | `low_delta, down, snipe` | `low_delta, down_g0, snipe` | `low_delta, down, wait` |
| After Q1 | `high_delta, down, wait` | `high_delta, down_g0, wait` | `low_delta, down, wait` |
| After Q2 | `low_delta, down, snipe` | `low_delta, down_g0, snipe` | **`high_delta, up, wait`** |

Purple marks Q1's equilibrium target. Green marks Q2's punishment target. Each node shows the ID, game state and prescribed move in LP, Mkt, Arb order. Solid edges follow the prescription. Dashed edges switch only Arb's action.

**Initial automaton** · [DOT](docs/amm-v6/reverse-0.dot)

[![Initial equilibrium with HS_1 highlighted after a low-fee attempt at gap zero](docs/amm-v6/reverse-0.svg)](docs/amm-v6/reverse-0.svg)

**Q1 (equilibrium)** requests `(high_delta, up, wait)` at the original `HS_1`. CGES chooses a high-fee opening with Arb waiting. The original tuple disappears from every branch. The node still numbered `HS_1` represents a different situation, so Q1 remains stored without constraining this node.

**After Q1** · [DOT](docs/amm-v6/reverse-1.dot)

[![Intermediate automaton with the original target absent and punishment state GS_14 highlighted](docs/amm-v6/reverse-1.svg)](docs/amm-v6/reverse-1.svg)

**Q2 (punishment)** requests `(high_delta, up, wait)` instead of `(high_delta, calm, snipe)` at `GS_14`, reached when Arb snipes at gap 2 under a high fee. Although both queries name the same move, they constrain different states in different graphs.

**After Q2** · [DOT](docs/amm-v6/reverse-2.dot)

[![Final automaton showing the restored equilibrium state HS_1 and punishment response GS_20](docs/amm-v6/reverse-2.svg)](docs/amm-v6/reverse-2.svg)

The original opening returns. Follow the solid edge `HS_1 → HS_2` to see Q1 applied. To see Q2, follow the dashed edge `HS_3 → GS_20` and then the solid edge `GS_20 → GS_15`. Both prescriptions are present in the final strategy.

**Why the payoff survives.** The opening snipe fails at gap 0. On all three equilibrium loops Arb waits, LP alternates fees with delta hedging and Mkt moves both up and down. A deviation at gap 2 can succeed once, but no reachable cycle contains a successful snipe. The revised punishment allows an upward move while retaining the high fee. Arb still cannot profit infinitely often.

**What the experiment establishes.** A local driver used CGES's cumulative restrictions with the payoff fixed to (0, 1, 1). We shuffled successor order in the final shortest-path search of [RunGraphSccSolver](src/main/java/com/cges/algorithm/RunGraphSccSolver.java) using a Java random generator seeded with 42. The repository solver is unchanged. We checked equality of the original and returning history and NBA states, the punishment state across Q2, and both prescribed moves. The initial set and outgoing transitions of all **337 reachable run-graph states** were identical before and after Q2. The intermediate path therefore remained feasible. Tie-breaking selected a different path, and the retained Q1 restriction determined the move on return.

## Ambiguous Deviation

Can A3 tell who deviated if two different moves lead to the same state?
In this four-player example, the answer determines whether a pure Nash
equilibrium exists. Both tools checked existence with no payoff restriction
and a global objective equivalent to `true`.

| What the next state reveals | CGES | EVE default (`n`) | EVE memoryless (`n`) |
| --- | --- | --- | --- |
| Either unilateral deviation leads to `s2` | No | Yes, `(0,0,1,1)` | No, 0 of 16 profiles |
| A1 leads to `s2`, A2 to `s3` | Yes, `(0,0,1,1)` | Yes, `(0,0,1,1)` | Yes, 4 of 64 profiles |

Payoffs follow the order A1, A2, A3, A4. Each player wants to reach
one of the states in its LTL goal.

| Player | Goal |
| --- | --- |
| A1 | `F (s6 ∨ s7)` |
| A2 | `F (s4 ∨ s5)` |
| A3 | `F (s1 ∨ s4 ∨ s7)` |
| A4 | `F (s1 ∨ s5 ∨ s6)` |

The diagrams label moves by the two active players, A1 and A2 at `s0`,
then A3 and A4 at `s2` or `s3`. All other players must play `a`.
States with payoffs loop forever. Orange arrows show unilateral deviations
from `(a,a)`. The dashed arrow shows both players switching to `b`.

### Hidden identity

![A1 and A2 can each move the game from s0 to s2. A3's action determines which of them wins.](docs/ambiguous/hidden.svg)

**CGES uses state histories.** Both deviations produce the history
`s0 → s2`, so A3 must choose the same response to both. Playing `a`
takes the game to `s4` or `s5`, making A2's deviation profitable.
Playing `b` takes it to `s6` or `s7`, making A1's deviation profitable.
Remembering the entire state history cannot resolve this ambiguity.

#### EVE witness and punishment responses

EVE's default non-emptiness check on [hidden.rml](docs/ambiguous/hidden.rml)
returned **YES** with winning coalition **A3, A4**. The green path shows
the entire witness graph returned by EVE. The orange branches illustrate
one way to complete that witness with punishment moves. EVE computed
punishment regions but did not export those moves in the witness.

![EVE's green path loops at s1. The reconstructed responses distinguish two visits to s2 by the previous joint move and lead to s4 or s6.](docs/ambiguous/hidden-eve.svg)

The [diagram](docs/ambiguous/hidden-eve.dot) shows full moves in order
(A1, A2, A3, A4). Dashed arrows mark unilateral deviations. The two
orange boxes labeled `s2` represent **one game state with two different
memories**. A3 remembers the joint move that led there. For this
illustration, A4 plays `a` in both cases.

**Why the payoff (0,0,1,1) is a Nash equilibrium.** The prescribed
`(a,a,a,a)` reaches `s1` and repeats forever. A3 and A4 already earn
one, the maximum payoff. Only A1 and A2 could gain by deviating.

| Opening move observed by A3 | Response at `s2` | Why the deviator still earns zero |
| --- | --- | --- |
| `(b,a,a,a)` identifies A1 | `(a,a,a,a)` reaches `s4` | A1 needs `s6` or `s7`. |
| `(a,b,a,a)` identifies A2 | `(a,a,b,a)` reaches `s6` | A2 needs `s4` or `s5`. |

Neither A1 nor A2 has another choice after the opening move. Both
destinations are absorbing, so no unilateral change of strategy pays.
The simultaneous deviation by A1 and A2 falls outside the Nash test.

<details>
<summary>How the EVE witness was extracted</summary>

The unmodified solver reported `Winning Coalition ['A3', 'A4']`.
We captured the two edges of `L_sigma` before plotting. Both carry the
empty set of true action variables, which encodes `(a,a,a,a)`.
For lasso printing only, we corrected the vertex lookup in `find_prefix`
locally to use vertex names consistently. The resulting prefix `[0,1]`
and cycle `[1,1]` agree with the captured graph.

</details>

**Could another equilibrium go through `s2`?** A3 wins there if the two
actions match, and A4 wins if they differ. Whichever player loses can
switch actions and win. This rules out every pure equilibrium path through
`s2`. Nash equilibrium still permits this response off the equilibrium path.

### Revealed identity

![Only A2's unilateral deviation changes destination, reaching s3. Both decision states share the same four outcomes.](docs/ambiguous/revealed.svg)

We redirect only `(a,b,a,a)` at `s0` to a new state `s3` with the same
moves and outcomes as `s2`. Now A3 can play `a` at `s2` and `b` at `s3`.
Both tools accept the path to `s1`. A4 can independently choose either
action at each of the two response states, giving four pure memoryless
equilibria with the same payoff.

<a id="cges-port-automaton-for-revealed-identity"></a>

#### EVE and CGES with revealed identity

Both tools find **(0,0,1,1)**. The green paths show the same play in
the game. The two states `HS_1` and `HS_2` on the right both represent
`s1`, so the extra step in the automaton does not change the outcome.

![Both paths loop at s1. After A1 deviates, the reconstructed EVE response reaches s4 and CGES reaches s5. Both reach s6 after A2 deviates.](docs/ambiguous/revealed-comparison.svg)

Dashed arrows mark unilateral deviations. Solid orange arrows show the
responses. Joint moves list actions in order A1, A2, A3, A4.

**Left — EVE witness with reconstructed punishments.** The default check
on [revealed.rml](docs/ambiguous/revealed.rml) returned `YES` with winners
A3 and A4. Only the green edges belong to EVE's witness graph (`L_sigma`).
EVE checked punishment regions without exporting the response moves.
We captured the edges before plotting and verified the lasso with the
prefix-printing correction described above.

For the orange branches, we chose `a` for A4 at both response states,
as in the hidden example. Here A3 can identify a unilateral deviator
from the state alone and play `a` at `s2` or `b` at `s3`.

**Right — CGES port automaton.** The orange branches come directly from
the [CGES output](docs/ambiguous/revealed-pa.dot). The
[comparison diagram](docs/ambiguous/revealed-comparison.dot) preserves all
nine states and eleven transitions of the [automaton](docs/ambiguous/revealed-pa.svg).

**Why this is a Nash equilibrium.** At `HS_0`, the move `(a,a,a,a)` takes
the game to `s1`. The automaton advances from `HS_1` to `HS_2` and loops
there while the game stays at `s1`. A3 and A4 already achieve their goals,
so neither can improve on the payoff **(0,0,1,1)**. Only A1 and A2 could gain.

| Deviation | Reconstructed EVE response | CGES response | Why the deviator still gets 0 |
| --- | --- | --- | --- |
| A1 switches to `b`, reaching `s2` | `(a,a,a,a)` → `s4` | `GS_3` chooses `(a,a,a,b)` → `s5` | A1 needs `s6` or `s7`. |
| A2 switches to `b`, reaching `s3` | `(a,a,b,a)` → `s6` | `GS_0` chooses `(a,a,b,a)` → `s6` | A2 needs `s4` or `s5`. |

At `s2`, A4's choice changes the destination from `s4` to `s5` while
A3's action keeps A1 from winning in either case. A1 and A2 have only
one available action after the opening move, and all three destinations are absorbing. Even changing a deviator's entire
continuation cannot improve its payoff. The distinct states `s2` and `s3`
let A3 choose the correct response using only the observed state history.

### Why the strategy definitions matter

Gutierrez, Najib, Perelli and Wooldridge distinguish **run-based**
strategies (state histories) from **computation-based** strategies
(joint action histories) in [EVE: A Tool for Temporal Equilibrium Analysis](https://doi.org/10.1007/978-3-030-01090-4_35)
([ATVA 2018 manuscript, pp. 8–9, Table 3](https://github.com/eve-mas/eve-parity/blob/7a245c3b24969729787ed672f4a9b8c872ec823d/atva18.pdf)).
Their [Artificial Intelligence article](https://doi.org/10.1016/j.artint.2020.103353)
defines a strategy as a finite-state machine whose memory update takes
the joint action as input. The proof of Theorem 3 uses that memory to
record the deviator and select a punishment
([2020 manuscript, pp. 13 and 24–26](https://github.com/eve-mas/eve-parity/blob/7a245c3b24969729787ed672f4a9b8c872ec823d/aij20.pdf)).
The two default verdicts are therefore consistent with their respective
observation models. EVE's memoryless mode agrees with CGES here because
each decision state has a unique state history. In general, a state-history
strategy can use more information than a memoryless one.

<details>
<summary>Models and commands to reproduce the results</summary>

| Variant | CGES input | EVE input | States / transitions |
| --- | --- | --- | --- |
| Hidden | [hidden.json](docs/ambiguous/hidden.json) | [hidden.rml](docs/ambiguous/hidden.rml) | 7 / 13 |
| Revealed | [revealed.json](docs/ambiguous/revealed.json) | [revealed.rml](docs/ambiguous/revealed.rml) | 8 / 17 |

We checked the initial states, labels, all joint moves and destinations,
and LTL equivalence across the two encodings. In EVE, variable `vi` is
false for action `a` and true for `b`. CGES checked all 16 payoff assignments
in each game. EVE reported A3 and A4 as the winning coalition in both
default runs.

Run from the CGES repository root with `cges` on PATH and EVE's Python
environment active. Set `EVE_SRC` to the absolute path of `eve-py/src` in
[EVE 7a245c3](https://github.com/eve-mas/eve-parity/tree/7a245c3b24969729787ed672f4a9b8c872ec823d).

```bash
models="$PWD/docs/ambiguous"
for game in hidden revealed; do
  cges --game "$models/$game.json" --rg-solver GRAPH_SEARCH
  (cd "$EVE_SRC" && python main.py n "$models/$game.rml" -v)
  (cd "$EVE_SRC" && python main.py n "$models/$game.rml" --strategy-class memoryless)
done
```

</details>

## Requirements

- Java 17 or higher
- Gradle wrapper (included)
- Docker runtime (optional)
- Dependencies:
  - Oink — parity-game solving
  - Z3 — SAT solving
  - Owl — LTL translation
  - Boost libraries (for the Docker build)

## Installation

### Build this fork

Use the included Gradle wrapper and make sure `oink` is on your `PATH`.
Run the examples from the repository root.

```bash
git clone https://github.com/arfarhadi/CGES.git
cd CGES
./gradlew installDist
export PATH="$PWD/build/install/cges/bin:$PATH"
cges --help
```

### Build with Docker

```bash
docker build -t cges .
```

## Usage

### Basic command structure

```bash
cges [OPTIONS] --game <file.json>
cges [OPTIONS] --game-explicit <file>
```

### Docker

```bash
docker run --rm cges --game data/test/query.json
```

### Command-line options

```text
--game              Input game in JSON format
--game-explicit     Input game in explicit format
--write-dot-cg      Write the concurrent game in DOT format
--write-dot-hg      Write the history game in DOT format
--write-dot-sg      Write the suspect game in DOT format
--write-dot-sol     Write the solutions in DOT format
-O, --output        Write assignments with Nash equilibria (default: stdout)
--rg-solver         GRAPH_SEARCH (default, SCC-based) or BMC
--query DIR         Explore alternative moves and write PA diagrams under DIR
--cumulative        Keep successful restrictions for the current payoff (requires --query)
--memory            Conserve memory by not storing solutions
```

## Interactive queries

Can CGES still find a Nash equilibrium with the same payoff if the main move
at a particular PA state is restricted to a chosen alternative? Start with
[the small query model](data/test/query.json).

```bash
cges --game data/test/query.json --query results
```

CGES prints the payoff, the original diagram path and the available state IDs
to standard error. Bold edges in the diagram mark the main moves.

1. For an **equilibrium query**, enter `HS_0`. Check the main move and enter
   `1` to try the first alternative.
2. For an independent **punishment query**, find the `GS_*` state reached by
   a deviation from `HS_0` in the **original** diagram. Enter its ID and
   select option `1`.
3. Enter `quit` to finish. At the state prompt, `next` advances to the next
   payoff with a solution. At the move prompt, press Enter to cancel.

By default, each query starts from the original solution for that payoff. You can also
try [forte-fig1.json](data/models/forte-fig1.json) or
[the Multipunish example](#multipunish-worked-example) by changing the game path.
Use the IDs and choices printed for that model. Query mode retains solutions
even when `--memory` is set.

### Cumulative queries on Multipunish

Use `--query` alone to compare independent alternatives against one original PA.
Add `--cumulative` to refine the **latest successful PA** for each payoff.

```bash
cges --game data/models/multipunish.json --query results --cumulative
```

1. Select `[A1:L,A2:L,A3:L]` with `next` if necessary. Open the DOT file printed by CGES.
2. At `HS_0` (game state `s0`), choose `(a,b,a)` if the current move is `(a,a,b)`.
   In the illustrated run this was option `2`. Skip this step if the opening is already correct.
3. In the **latest** diagram find the equilibrium state at `s3` (here `HS_1`).
   Change `(a,a,a)` to `(a,b,a)` (here option `1`). If the new diagram still
   prescribes `(a,a,a)` at another internal copy of `s3`, repeat on that copy.
4. Check for `s0 → s3 → s6 → s8` with moves `aba, aba, aab`.
   [Compare the two zero-payoff diagrams](#equilibrium-queries-for-both-zero-payoff-solutions).
   State IDs and option numbers can change after each solve. Use the printed move labels.
5. Enter `next` to start fresh at the next payoff. For `[A1:W,A2:L,A3:L]`, try
   the punishment state at `s3` reached from `HS_0`. If it plays `(a,a,a)`,
   request `(a,b,a)` to [match PRALINE](#matching-praline-with-punishment-queries).

You can mix equilibrium (`HS_*`) and punishment (`GS_*`) queries within a payoff.
Each successful choice locks a move at that internal state **if it remains reachable**.
Other copies of the same game state can still choose differently. A locked state has
no alternative moves. A failed, invalid or cancelled query leaves the latest PA and
all earlier restrictions intact. Use `quit` and start a new session to revisit an earlier
choice. Restrictions are not saved across sessions.

#### When a restricted state disappears and returns

**A cumulative restriction survives even when its state disappears from the current port automaton.**
In this separate [Multipunish](data/models/multipunish.json) run, all three equilibria
have payoff `(0,0,0)`. The game state `s3` remains visible throughout. What disappears
is one particular **run state**, which pairs a history state with Büchi automaton memory.

We kept the opening `aab` in this run. In the cumulative session above, select
`[A1:L,A2:L,A3:L]` and go straight to the equilibrium state at `s3`.
We entered `HS_1`, then `1` twice, once per diagram, checking that option 1 was
`aba` each time. Solver choices and IDs can vary. The same printed ID refers to
different internal states in the first two diagrams.

| Port automaton | Internal state at `HS_1` | Main move there | Stored restrictions | Equilibrium path |
| --- | --- | --- | --- | --- |
| Initial | A | `aaa` | None | `s0 → s3 → s4` |
| After query 1 | B | `aaa` | A → `aba` | `s0 → s3 → s4` |
| After query 2 | A | `aba` | A → `aba`, B → `aba` | `s0 → s3 → s6 → s8` |

Blue and purple highlight **A** and **B**, two different Büchi memories at `s3`.
Green marks the other equilibrium states. Orange nodes show punishments and their
suspects. Dashed arrows mark deviations. Read `aba` as `(a,b,a)` in agent order.

**[Initial automaton](docs/multipunish/return/pa0.dot) · A prescribes `aaa`**

![Blue A at s3 prescribes aaa to s4.](docs/multipunish/return/pa0.svg)

**[Query 1](docs/multipunish/return/pa1.dot) · Request `aba` at A**

![Purple B replaces A at s3 and still prescribes aaa to s4.](docs/multipunish/return/pa1.svg)

The solver can use B because only A is restricted. The first request succeeds
even though the equilibrium path is unchanged. The restriction does not require
the solution to visit A.

**[Query 2](docs/multipunish/return/pa2.dot) · Request `aba` at B**

![Blue A returns and now prescribes aba to s6, followed by aab to s8.](docs/multipunish/return/pa2.svg)

The second request targets B. When A returns, **the first request** determines
its move. Play now reaches `s8` and stays there. As at `s4`, all three agents lose.

**How we checked the return.** [RunGraph](src/main/java/com/cges/graph/RunGraph.java)
copies the existing `forced` map when adding a restriction. Its keys are complete
`RunState` values. [QuerySession](src/main/java/com/cges/QuerySession.java) carries
the updated graph forward after each successful cumulative query. Exporting a new
diagram changes the visible state IDs without pruning that map.

Temporary diagnostic logging compared the first key with the run states in each
new export using Java equality. After query 1 the key was absent from the export
but still mapped to `aba`. After query 2 it was present again and its actual
main move was `aba`. The linked DOT files retain the full Büchi labels.

### Compare the diagrams

Each session creates a new `results/cges-*` directory. For the two successful
queries above, open these files in that directory.

| File | Port automaton |
| --- | --- |
| `solution-1-0.dot` | Original |
| `solution-1-1.dot` | Equilibrium query |
| `solution-1-2.dot` | Punishment query |

The first number counts payoffs with solutions. The second counts successful
queries for that payoff, starting at zero for the original. To render all
three diagrams, run this command **inside the session directory** with Graphviz installed.

```bash
for file in solution-1-*.dot; do
  dot -Tsvg "$file" -o "${file%.dot}.svg"
done
```

### Interpret the result

| State | What CGES restricts |
| --- | --- |
| `HS_*` | Safe moves at one history/Büchi product state on the equilibrium path |
| `GS_*` | Eve’s proposal at one punishment vertex in the parity game. Oink solves the restricted game and CGES recomputes safe transitions. |

A successful query preserves the payoff. If the selected state remains
reachable, it uses the requested move. The solution may also avoid that
state entirely. IDs are local to each diagram, and several PA states can
represent the same concurrent game state. Compare state labels and the
paths leading to them before concluding that a game state disappeared.

`No alternative moves` means there is no other candidate at that state.
`No equilibrium for this payoff under the restriction` means the solver
found no solution for the chosen restriction. Neither outcome writes a new diagram.

### Test both solvers

From the repository root, run the [integration tests](src/test/query.py)
with Python 3. They exercise both query types and a restriction that prevents
an equilibrium, using both `GRAPH_SEARCH` and `BMC`.

```bash
python3 src/test/query.py build/install/cges/bin/cges
```

## Performance

### Gossip benchmark with three runs per model

We measured **wall-clock time in seconds** from process launch to exit,
including runtime startup, input loading and external solvers. Each median
uses three fresh processes on the same machine. CGES ran three passes from
2 to 8 players. EVE ran later, with three consecutive trials at each size.

CGES enumerates payoff assignments. EVE checks whether **any** equilibrium
satisfies the property (E-Nash). The columns compare elapsed time for these
two workflows on the same negative instances. Only the CGES solve column
uses an internal timer, taken from the rounded `Solving took ... overall` log.

| Players | CGES assignments | CGES runs 1 / 2 / 3 | CGES median wall | EVE runs 1 / 2 / 3 | EVE median wall | CGES median solve |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 2.814 / 4.486 / 2.767 | **2.814** | 0.501 / 0.835 / 0.905 | **0.835** | 1.397 |
| 3 | 8 | 4.117 / 4.586 / 3.010 | **4.117** | 0.477 / 0.749 / 0.746 | **0.746** | 2.562 |
| 4 | 16 | 6.290 / 6.449 / 4.884 | **6.290** | 0.608 / 0.648 / 0.992 | **0.648** | 4.976 |
| 5 | 32 | 12.459 / 12.291 / 13.766 | **12.459** | 1.138 / 1.654 / 1.616 | **1.616** | 11.060 |
| 6 | 64 | 28.731 / 29.603 / 22.918 | **28.731** | 4.262 / 3.485 / 3.419 | **3.485** | 26.750 |
| 7 | 128 | 107.219 / 107.924 / 85.768 | **107.219** | 16.723 / 16.983 / 15.838 | **16.723** | 104.820 |
| 8 | 256 | 543.430 / 603.543 / 450.872 | **543.430** | 116.257 / 141.064 / 144.596 | **141.064** | 540.780 |

The [CGES models](data/models/) use `g_i` where the
[EVE models](https://github.com/eve-mas/eve-parity/tree/7a245c3b24969729787ed672f4a9b8c872ec823d/eve-py/src/experiments)
use `!s_i`. Under this mapping the initial conditions, updates, individual
goals and global property agree. All 42 runs completed. No equilibrium
satisfied the global objective. It requires all gossip propositions to hold
continuously from some point onward. Whenever they all hold, the model forces
every agent to leave its labelled state on the next step. These timings
therefore measure a complete search with no satisfying outcome.

#### Test environment

| Component | Configuration |
| --- | --- |
| System | Debian GNU/Linux 13, x86-64 |
| CPU | Intel Xeon Platinum 8370C at 2.80 GHz, quota equivalent to 4 CPUs |
| Memory | 16 GiB container limit, 12 GiB maximum Java heap |
| CGES runtime | OpenJDK 21.0.13, `-Xmx12g -XX:ActiveProcessorCount=4` |
| CGES software | CGES ([source snapshot](https://github.com/arfarhadi/CGES/tree/95fd875bd42dae41b4e4acfee8bf270fe931f120)), Owl 21.0, Oink, `GRAPH_SEARCH` |
| EVE software | [eve-parity 7a245c3](https://github.com/eve-mas/eve-parity/commit/7a245c3b24969729787ed672f4a9b8c872ec823d), Python 3.12.16, Spot 2.17.3, python-igraph 1.0.0, PGSolver 5.0 (OCaml 4.14.2) |
| Method | Sequential processes, default logging, no interactive queries or graph export |

To repeat one run after installation, set `n` to the desired player count.

```bash
n=8
time env JAVA_TOOL_OPTIONS="-Xmx12g -XX:ActiveProcessorCount=4" \
  cges --game "data/models/gossip${n}.json" --rg-solver GRAPH_SEARCH
```

For EVE, run the following from `eve-py/src` with the Spot environment
active and PGSolver installed at `../pgsolver/bin/pgsolver`.

```bash
n=8
time python main.py e "experiments/gossip_protocol_enash${n}.rml"
```

### Gifford replica control

Each cell for a tool reports **median wall time in seconds** over three fresh
processes in the [Gossip test environment](#test-environment). The 72
[recorded runs](data/models/gifford/times.csv) alternated CGES and EVE
sequentially. Timing includes startup, input parsing and external solvers.
CGES used the same build with the explicit JSON parser fix in this revision.
Previously, explicit games always used `true` for the global goal. The
[regression test](src/test/explicit_goal.py) checks both properties and the
default when the goal is absent.

| Players | States | Joint moves across states | CGES FG (s) | EVE FG (s) | CGES GF (s) | EVE GF (s) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 8 | 2.767 | 0.428 | 3.050 | 0.431 |
| 3 | 4 | 20 | 3.731 | 0.799 | 5.083 | 0.457 |
| 4 | 5 | 48 | 5.805 | 1.178 | 8.319 | 0.879 |
| 5 | 6 | 112 | 12.520 | 3.437 | 13.947 | 1.674 |
| 6 | 7 | 256 | 42.360 | 13.926 | 53.375 | 5.839 |
| 7 | 8 | 576 | 289.874 | 56.592 | 289.917 | 36.089 |

Both tools agreed in every completed run. The two columns per tool vary
only the global property. Player i always wants `G F (si & X s0)`, meaning
that its turn ends with a return to s0 infinitely often.

- **FG — No.** `F G !(s1 | ... | sn)` requires staying at s0 eventually.
  Every visit to s0 forces s1 next, so no play can satisfy it.
- **GF — Yes.** `G F s0` holds on every play. A strict majority of yes votes
  returns the game to s0, and a failed vote advances to the next player.
  The last turn always returns to s0. An equilibrium can rotate the turn
  that ends each round, giving every player payoff 1. On earlier turns
  only the current player votes yes, and on the selected turn all vote yes.
  No player can improve on 1.

CGES enumerates all 2^n payoff assignments. EVE's existential query can
stop at the first witness. The GF timings therefore include different
amounts of search. The table compares end-to-end commands, and model
generation and equivalence checks are excluded.

The [models and scripts](data/models/gifford/) use EVE's
[Gifford experiments](https://github.com/eve-mas/eve-parity/tree/7a245c3b24969729787ed672f4a9b8c872ec823d/eve-py/src/experiments)
for FG. For GF we replaced only the property. EVE's separate six-player
`examples/gifford` also changes individual goals to `G F s0`.
For both properties and every size from 2 through 8, the checker compared
the initial state, labels and every (source, joint vote, destination)
triple with EVE's generated arena. Spot checked LTL equivalence for all
individual goals and the global property. The eight-player models passed
with 9 states and 1,280 transitions. Timing stopped before the first
eight-player run completed, so there is no median for that size.

To reproduce the checks and timings, activate EVE's Python environment,
install CGES with the parser fix and set `CGES` to the absolute executable
path. The benchmark writes `rerun.csv` in the model directory.

```bash
export EVE_SRC=/absolute/path/to/eve/eve-py/src
export CGES=/absolute/path/to/bin/cges
cd data/models/gifford
python models.py
python bench.py
```

### PRALINE, CGES and EVE on Figures 10 and 11

All three tools found a pure Nash equilibrium with payoff `(0,0,1)` at every size in Figure 10.
In Figure 11, **only EVE found an equilibrium**. The difference turns on what the players can observe after a deviation.

We tested all 16 [EVE benchmark models](https://github.com/eve-mas/eve-parity/tree/7a245c3b24969729787ed672f4a9b8c872ec823d/eve-py/src/experiments)
with no payoff restriction. Alice wants `F p`, Bob wants `F q` and Charlie wants `G !(p | q)`.
Payoffs follow that order, so `(0,0,1)` means that neither proposition ever occurs.
Each table reports **median wall-clock seconds over three runs**. All three repetitions agreed on each answer.

#### Figure 10 — distinguishable deviations

In `bisim_ne1.rml` through `bisim_ne8.rml`, Alice and Bob can choose matching actions at the start.
For a fixed recommendation, a unilateral switch by Alice and one by Bob lead to different successor states.
Charlie can therefore identify whom to punish from the observed state and prevent that player from reaching their goal.
All three tools returned `(0,0,1)`.

| Game states | PRALINE (s) | CGES (s) | EVE (s) |
| ---: | ---: | ---: | ---: |
| 6 | 0.185 | 3.739 | 1.202 |
| 9 | 0.493 | 3.417 | 2.388 |
| 12 | 0.701 | 4.182 | 4.929 |
| 15 | 1.158 | 4.319 | 10.513 |
| 18 | 1.581 | 5.454 | 18.977 |
| 21 | 1.643 | 4.946 | 25.175 |
| 24 | 2.226 | 6.400 | 35.366 |
| 27 | 2.658 | 5.934 | 50.916 |

#### Figure 11 — indistinguishable deviations

In `bisim_none1.rml` through `bisim_none8.rml`, PRALINE and CGES found **no pure Nash equilibrium**.
EVE returned `(0,0,1)` at every size.

| Game states | PRALINE (s) | CGES (s) | EVE (s) |
| ---: | ---: | ---: | ---: |
| 5 | 0.299 | 3.521 | 0.786 |
| 8 | 0.382 | 3.518 | 1.411 |
| 11 | 0.489 | 3.739 | 2.348 |
| 14 | 0.804 | 3.806 | 4.290 |
| 17 | 1.159 | 4.692 | 7.072 |
| 20 | 1.080 | 3.924 | 10.319 |
| 23 | 1.309 | 4.278 | 13.124 |
| 26 | 1.552 | 4.514 | 19.187 |

#### Why the answers differ

Consider the five-state game with actions named as in the CGES encoding.
If Alice and Bob both play `a` at `s0`, the game reaches the safe state `s2`.
If either switches to `b` alone, both deviations produce the same state history, `s0 → s1`.

At `s1`, Charlie faces two incompatible requirements.

- If Charlie plays `a` or `b`, Alice can choose a response that reaches `p`.
- If Charlie plays `c` or `d`, Bob can choose a response that reaches `q`.

With pure strategies, a deviator can predict Charlie's prescribed action from the strategy profile.
PRALINE and CGES use state histories, so Charlie must choose the same action for both possible deviators.
No action blocks both. Starting with mismatched actions also fails in this game because Charlie can
unilaterally steer the next move to safety if the prescribed outcome would visit `p` or `q`.

EVE's joint-action history distinguishes the two deviations. Charlie can play `c` or `d` after Alice deviates
and `a` or `b` after Bob deviates. Either punishment keeps the actual deviator from winning.
See [Ambiguous Deviation](#ambiguous-deviation) for the strategy definitions and references.

#### Timing and comparability

We ran 144 fresh processes sequentially, rotating tool order between repetitions.
Timing included startup, parsing and external solvers, with no strategy export.
The host ran Debian 13 on an Intel Xeon Platinum 8370C with a four-CPU quota and 16 GiB of RAM.
We used [PRALINE](https://github.com/romainbrenguier/Praline/tree/430b2ceb30166cb5fcb77cda99387bbe7d296277) (OCaml 4.14.2),
CGES (parser from `a2e23db`, OpenJDK 21, `GRAPH_SEARCH`) and EVE (`7a245c3`, Python 3.12, `n`).

PRALINE had the lowest median on all 16 inputs. CGES first overtook EVE at 12 states in Figure 10
and 14 states in Figure 11. These measurements include different amounts of work.
CGES checked all eight payoffs, while EVE could stop at the first successful coalition.
PRALINE solved Büchi objectives prepared offline by recording whether each proposition had occurred
and whether both had remained absent. These flags reveal only state history.
The tables count original game states, before adding the flags. For example, the 27-state game
had 61 reachable states in PRALINE. Input conversion was excluded for all tools.

### Historical Gossip comparison

The following benchmark figures are retained from the repository's earlier README. They compare CGES with [EVE](https://github.com/eve-mas/eve-parity) on the gossip protocol.

| Players | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| CGES | 0.2s | 0.4s | 0.6s | 1.4s | 3.8s | 20.1s | 167.3s |
| EVE | 0.1s | 0.2s | 1.1s | 13.5s | 310.4s | >2 hours | N/A |

These are historical results from the previous README; hardware and experimental configuration are not specified here. Treat them as indicative rather than as a reproducible benchmark.

## Research and presentation materials

CGES builds on the coordination model of Reo and port automata. Live integration with LLM agents remains future work.

### IAL 2026 — Rationality Comes From Why

**Rationality Comes From Why: Determinism for Reliable Multi-Agent Systems**

Alireza Farhadi, Mohammad Izadi, Jafar Habibi, and Tobias Meggendorfer<br>
The 13th Annual Conference of the Iranian Association of Logic (IAL), September 13, 2026.

- **Short paper**: [IALC2026-ShortPaper.pdf](IALC2026-ShortPaper.pdf)
- **Presentation slides**: [IALC2026-Presentation.pdf](IALC2026-Presentation.pdf)

The paper characterizes the determinism of the Port Automaton (PA) connector generated by rational synthesis and presents a contrastive “why X, not Y?” query for exploring alternative moves.

### ExCoS 2025 Workshop Materials

- **Extended abstract**: [ExCoS2025-ExtendedAbstract.pdf](ExCoS2025-ExtendedAbstract.pdf)
- **Presentation slides**: [ExCoS2025-Presentation.pdf](ExCoS2025-Presentation.pdf)

## Contributing

Contributions, bug reports, and feature requests are welcome. To contribute:

1. Fork the repository.
2. Create a feature branch (`git checkout -b feature/my-change`).
3. Commit your changes (`git commit -m "Describe my change"`).
4. Push the branch (`git push origin feature/my-change`).
5. Open a pull request.

## Acknowledgments

CGES builds on the following open-source projects:

- [Owl](https://github.com/owl-toolkit/owl) for LTL translation.
- [Oink](https://github.com/trolando/oink) for parity-game solving.
- [Z3](https://github.com/Z3Prover/z3) for SAT solving.
- [EVE](https://github.com/eve-mas/eve-parity) for the benchmark comparison.

## Contact

For questions about CGES and the associated research, contact:

- **Alireza Farhadi** — [alireza.farhadi@gmail.com](mailto:alireza.farhadi@gmail.com)
