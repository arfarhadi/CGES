# CGES rational synthesis in Lean 4

Use Lean 4.19.0 with the bundled Std library. From the repository root run

```sh
cd formalization
lake build
lake env lean Check.lean
for test in *Tests.lean; do lake env lean "$test" || exit 1; done
```

With elan installed the lean-toolchain file selects the version automatically.

## Scope of the reduction

Strategies are pure functions of nonempty state histories. Actions must be
legal on every history, including histories off the outcome. The deterministic
transition function is total, with only legal tuples used in the reduction.
Goals and the global requirement are predicates on infinite state sequences.
For LTL instantiate these predicates with satisfaction on the labelled trace.
The payoff predicate v designates exactly the winners.

* suspect_prefix characterizes filtering from the initial losers after n moves.
* persistent_iff builds a legal unilateral strategy from compatible actions
  on a single path, falling back to the original strategy elsewhere. The
  converse uses the deviator's action at each observed prefix.
* outcome_unique proves determinism for a fixed profile.
* nash_iff_eve relates Nash equilibrium to the suspect objective for a fixed
  legal profile with a matching outcome. A profitable deviation would keep
  that loser in every suspect set, witnessing an AdamPath. Paths that lose
  all suspects cannot witness a profitable unilateral deviation.
* synthesis_iff lifts both directions to existence with a fixed payoff and
  global requirement. Eve's proposals here come from a state-history profile.

## History game and LTL

History.lean gives an independent semantic model of FormulaHistoryGame.java.
The core has constants, atoms, Boolean connectives, X and strong U. F, G,
release and weak until are defined by expansion into this core. Sat uses
absolute positions on infinite words and a finite witness for strong until.

* until_split derives the one-step recursion from witness semantics.
  expand_sat and tick_expand prove unfolding and consumption of one letter.
  residual_sat iterates these results for arbitrary prefix lengths.
* lift_run, project_run, canonical and run_iff establish a bijection of
  legal runs for each joint action stream. Projection forgets only goals.
  The original state labels and hence any global LTL property are unchanged.
* prefix_residual and history_correct allow any continuation matching labels
  strictly before n. The goal stored at n still reads position n.
* payoff_preserved and matches_iff connect residual goals to Matches when
  game goals have the stated LTL interpretation.

This model uses raw formula trees. It does not claim a finite bound on their
syntactic growth or verify OWL simplification, Java enumeration or caching.
The explicit suspect-game construction, parity reduction and solving,
safe edges and lasso extraction remain separate proof tasks.

## Finite representation (FiniteHG.lean)

FH.Covered means there exists a list containing every element. The basis B
contains all subformulas of all agent goals. Each table maps valuations
of B to a Boolean. Initially it selects the goal bit. A transition on l
precomposes the table with back(l), which reconstructs current bits from
next bits using the until recurrence. No new coordinates are allocated.
The bound for m agents and k distinct basis elements is |S| * (2^(2^k))^m
by counting functions. Lean proves finite coverage directly without counting.

continuation connects the code with the raw residual for every compatible
suffix. finite_history combines this with finite coverage of nodes. lift_run
and unique_run relate transitions to the original game. finite_edges gives
a list containing precisely the legal edges of the full product under a
finite nonempty action alphabet. Reachable edges are a subset.
This is a classical existence proof with extensional tables. It does not
verify the termination of the Java implementation or bound raw syntax.

## Explicit suspect game (SuspectGame.lean)

Eve vertices pair finite history nodes with Boolean masks of possible losers.
Adam vertices add the proposed joint move. Play records the Eve vertices,
with the intermediate Adam vertex determined by a legal state-history
profile. respond merges compliance and observable deviations. Only nonempty
successor masks are retained. With no losers the winning condition is vacuous.
The full product includes unreachable vertices.

* compliant and changed characterize both branches. A changed observation
  retains every possible unilateral explanation. shrinks excludes re-entry.
* invariant, project, lift_play and canonical relate explicit plays to AdamPath.
  history and goal_at recover the finite LTL monitor along a play.
* witness uses finiteness of agents to find a persistent suspect. persistent
  and play_iff characterize unilateral outcomes, including unchanged moves.
* nash_iff and synthesis use profiles over state histories as Eve policies.
  They do not assume that a memoryless policy on finite nodes suffices.
* finite_vertices and finite_edges cover both turns given finite states,
  agents and a finite nonempty action alphabet. The proof is classical.

This stage does not verify Java or the subsequent parity reduction.

## Parity product (Parity.lean)

Monitor is a total deterministic transition-coloured automaton with an odd
upper bound m. Use m for an uncoloured transition. MinEven requires a
recurring even priority that eventually bounds all colours from below.
MaxOdd tests both vertex positions per round. flip proves the conversion
to Adam priorities m-c and neutral Eve priorities after entry. The entry
priority is unrestricted. resume permits cutting a finite prefix when the
automaton resumes in the state reached on that prefix.

first consumes the current Eve label. second keeps the monitor state.
lift_play and project relate plays, sync forces the monitor run, and parity
relates the objectives. strategies transfers causal, everywhere legal Eve
policies in both directions. The choice at Eve is the underlying Adam
vertex. Its product fields are forced. Policies see prefixes of Eve vertices
and can reconstruct their own previous proposals. Wins quantify over infinite
plays. finite_game covers both vertex sets and exactly enumerates each edge
relation for finite SG ingredients and a finite monitor.

Recognizes is an explicit hypothesis on the supplied DPA language over
proposition and suspect bits. objective, transfer and nash_parity specialize
the product to CGES. The last theorem assumes a legal profile, matching
payoff and the LTL interpretation of game goals. This does not certify OWL
translation, Java reachability optimizations, positional determinacy or Oink.

## Positional determinacy (Positional.lean)

For a finite total arena, true denotes Odd and false denotes Even. Wins uses
the largest infinitely recurring priority. HistoryWin allows arbitrary pure
strategies on finite histories (previous vertices newest first, current vertex
separate). Forces quantifies over every infinite play respecting one player's
fixed choice. positional_determinacy constructs a winner map and a single
legal selector for both players. Its restriction to each owner's vertices wins
simultaneously from all that player's winning starts. memoryless gives the
pointwise equivalence. no_counter constructs the play of two opposed policies.

The proof inducts on a finite list covering an active region R. Leaving R
has a prescribed winner. Temporarily remove a maximum-priority vertex z
and award it to the player of that parity. If this provisional winner holds
at z, restore it using add_vertex (infinitely many visits or a winning tail).
Otherwise take z and the opponent's provisional region as a closed region
relative to R. Its prescribed plays cannot return to z. Solve the strictly
smaller remainder with fixed exits and use glue to combine strategies.

paired equates the vertex convention with PG.MaxOdd. product_memoryless
specializes to finite total products with PG.first and PG.second. Totality
is an explicit premise: the unrestricted Cartesian product can contain
dead vertices, e.g. empty suspect masks. Apply to a total subarena or prove
the chosen completion correct. This proves existence, not Oink correctness.

## Independent Oink checker (Lean 4.19.0)

Build with `lake build`. Run from this directory:

```sh
.lake/build/bin/oinkcheck examples/mixed.pg examples/mixed.sol
python3 test_checker.py
# Optional differential tests, requires Oink only for generating solutions
python3 test_checker.py /path/to/oink
```

The standalone checker does not call Oink. Exit 0 means accepted, 1 means
rejection or input error, 2 means wrong argument count. Supply the original
game and full solution in the same numbering. Supported CGES/Oink subset:
nonempty total max-parity game, dense IDs 0..n-1 in any order, semicolon
terminated records, parity and paritysol headers (count or maximum ID).
Game rows are id priority owner successors with comma-separated successors
(no internal whitespace) and optional simple quoted label without semicolons.
Solution rows are id winner [successor]. 0 means Even, 1 Odd. A move is
required where owner wins. At other vertices all successors are checked.
A missing move there is filled with the first legal edge to totalize the
selector. File decoding, ID checks and conversion in Main.lean are tested
but outside the proof. Certificate.lean proves the Boolean check on Input.

For each vertex t whose priority favours the opponent of the declared
winner, explore the strategy graph through priorities at most pr(t).
Validate a forward-closed set containing t with no such edge back to t.
A return would give a repeatable losing cycle. Conversely, every losing
infinite path has a recurrent vertex of maximal recurring priority, forcing
a forbidden return. grow_safe proves the finite search budget suffices.
check_iff proves equivalence to Pos.Cert for a total graph. verified proves
the submitted selector forces each declared winner and the winner agrees
exactly with history-dependent winnability. This is a list-based reference
implementation, intended for verification rather than large-game throughput.

## Certified safe transitions (SafeTransitions.lean)

Run `lake build && lake env lean SafeTests.lean`. The executable Lean
function SafeTS.checked takes a certificate input, outgoing (move,target)
pairs and an entry list per move. None means certificate failure. Some []
means a valid certificate and no retained edges. The tests cover an empty
deviation set, all winning, mixed DPA contexts, all losing and invalid input.

The filter mirrors DeviationSolver.hasNoLosingDeviation on the unrestricted
graph. Every observable deviation must be Odd-winning across all reachable
non-deviation DPA contexts at the same history node. A query may separately
restrict candidates. checked_iff, uniform, rejected and greatest show the
filter retains exactly the largest subset meeting that condition and uses
one certified selector. This does not imply a live infinite path or an
accepting equilibrium on every retained path.

Before follows compliant prefixes. Entry reads the source label and uses
the incoming converted priority at the first changed observation. Exact
specifies the tables. built_exact constructs them classically with finite
covers of moves and monitor states. Complete requires the vertex numbering
to include all deviation entries. safe_successor supplies a winning start
under this premise. safe_path tracks DPA memory along a safe run.
Faithful requires decoded edge and priority preservation. splice and
punishment interpret numbered plays following the selector as LTL
punishment, assuming the DPA recognizes the goal and the displayed
observations match. They do not prove Java numbering correctness, OWL
translation, or extraction of an entire equilibrium profile. The pure
list filter is executable. The classical table construction is a specification.

## Safe transition system × nondeterministic Büchi automaton (RunGraph.lean)

Run `lake build` then `lake env lean RunGraphTests.lean`. The latter runs
eight guards and proves an infinite accepting example. starts requires an
outgoing safe move at the initial history. transitions reads the source
label, applies the optional move guard, and emits (destination, accepting).
Membership models Java set semantics. Duplicates are permitted in Lean
lists. The same destination with different acceptance flags remains distinct.

project recovers a compatible joint action at every step. lift_run combines
a safe run and a compatible NBA run. language is an exact characterization
for the unrestricted product. restricted_sound proves that imposing a guard
cannot introduce new accepted paths. finite_graph covers all pairs and
enumerates exactly the reachable vertices and marked edges. The reachable
list uses classical filtering, not an executable reachability algorithm.
finite_cges specializes to the finite table history representation.

safe_iff uses the checked certificate and Exact deviation index to characterize
safe runs. correct and nonempty_iff additionally assume the NBA language is
the global requirement conjoined with the prescribed winner/loser goals and
that game predicates have their stated LTL interpretation. Protected quantifies
over numbered deviation entries. Coverage of those entries, Java/OWL fidelity,
lasso extraction and end-to-end profile construction are separate obligations.

## Accepting lasso extraction (Lasso.lean)

Build with `lake build` then run `lake env lean LassoTests.lean`.
Lasso.search takes the STS, the transition-based NBA, a move guard and a
list covering the product vertices. Its correctness requires that cover.
Use finite product IDs with decidable equality for execution. The abstract
finite_lasso theorem only needs RG.FiniteGraph and uses classical equality.

Each tape cell records a source vertex and the mark of its outgoing edge.
The stem ends at root. The nonempty loop is (root,true) :: back, returning
to root. play unfolds both vertices and marks. The accepting edge is placed
first by choosing its source as root. No minimality is required.

grow_spec proves that one new vertex per iteration suffices with the cover
length as fuel. The extractor looks for a reachable marked edge with a
return path. repeated proves that an accepting infinite walk supplies such
an edge in a finite graph. sound, complete, unfold_valid and periodic prove
the finite witness and its infinite interpretation. search_none certifies
negative answers under the same coverage hypothesis. cges_lasso composes
this result with RG.nonempty_iff and retains its NBA and indexing assumptions.

This reference search can repeat reachability searches. It proves the same
existence criterion as the SCC approach without verifying the Java SCC/BMC
code, shortest-lasso selection, or equilibrium strategy construction.

## Finite-memory Nash implementation (Profile.lean)

Run `lake build`, `lake env lean Check.lean` and `lake env lean ProfileTests.lean`.
The last command tests the phase clock and public-history reader on small
examples. It does not instantiate the entire theorem on a Java game.

FM.lasso_nash consumes a valid accepting witness. FM.search_nash consumes a
successful search on a covering vertex list. Both use a checked certificate,
the exact entry and transition index, complete deviation starts, faithful
numbering and Routing (numbered Adam vertices are Even and every permitted
response has a numbered successor). Other hypotheses are a legal fallback at
each state, finite DPA memory, correct DPA/NBA languages and LTL interpretation.
No premise assumes Nash or that a unilateral strategy is memoryless.

The public transducer stores either (finite stem/loop index, DPA memory)
or a numbered Eve vertex. A single safe move is fixed for each phase.
The phase lemma preserves both adjacent history nodes across wraparound.
The DPA advances independently. If the expected state is observed, the
controller stays on plan. Otherwise it selects a compatible numbered
entry using only the observed state. In punishment mode it follows the
certified selector then routes the new observed state. response_unique
shows that all explanations agree on the updated history and suspect mask.
track and switch reconstruct the actual certified continuation. plan_nash
uses the previous suspect-game equivalence to handle arbitrary unilateral
strategies, including deviations that never change the observed path.

This is a classical finite-memory construction using choice (including
selection from hidden move witnesses and routing). The profile is not an
executable Java exporter. The external language and numbering premises
are explicit. The result is a soundness direction, not SPE or completeness
of the full rational synthesis pipeline.

## Completeness for arbitrary pure equilibria (Completeness.lean)

Use Lean 4.19.0. Run `lake clean && lake build && lake env lean Check.lean`.
The central theorem is CGES.Completeness.nash_search. It applies to the
unrestricted product for a fixed payoff. The input profile may depend on
the entire public state history. There is no periodicity or memory bound
on its outcome.

* contexts propagates an implication from residual tables to the DPA
  language along every compliant prefix. Consequently two DPA states
  associated with the same history node need not coincide.
* strategy replays the original equilibrium prefix with the observed
  Eve states of the continuation. Its input is a finite list of past
  numbered vertices plus the current one. replay_ok justifies this
  reconstruction at every Eve turn.
* continuation_win shows a persistent successful suspect would induce
  a profitable unilateral deviation in the original equilibrium.
  entry_win uses the replay strategy to win at every indexed entry,
  even those reached by a different compliant prefix.
* protected_run and accepted preserve the original outcome through
  the safety filter and NBA product. nash_search then uses finite lasso
  completeness. failure_excludes_ne gives the contrapositive.
* synthesis_iff combines this with FM.search_nash. finite_memory derives
  a finite-memory equilibrium with the same payoff and global property.
  It may have a different outcome from the input equilibrium.

Hypotheses include a checked certificate, faithful numbered edges and
priorities, Odd ownership of Eve vertices and coverage of all legal Eve
proposals (FullEve), exact indexing, inclusion of goals in the table
basis, correct automaton languages and semantic interpretations, and a
cover of product vertices for search. FullEve is local and does not
assume a winning strategy. The reverse implication also uses the routing,
entry coverage, fallback and finite monitor hypotheses of Profile.lean.
No claim of verification of external OWL translation or Java data import
is made. The assumptions are for unrestricted synthesis, not forced queries.

## Reachable parity game

Reachable.lean takes a finite cover of the product and starts at every
legal observable deviation after a nominal history (SafeTS.Before).
Bounded exploration and duplicate removal give a bijection between
reachable vertices and consecutive zero-based indices. The successor
rows contain exactly the product edges. The proofs derive Complete,
Faithful, Routing and FullEve for these rows, independently of the
candidate winner and strategy fields. Checking those fields still
requires Verify.check. The specification uses classical decisions for
predicates. It does not certify the Java traversal order or file I/O.

## Unified rational synthesis theorem

`CGES.Algorithm1.total_correctness` in Algorithm1.lean concerns a fixed
Boolean payoff and global LTL requirement. For the finite model it builds
the reachable parity numbering, the safe-transition index and the run
graph cover. Success is equivalent to existence of a Nash equilibrium
among arbitrary history-dependent profiles. Each returned lasso induces
a finite-memory profile with that unique outcome. Failure rules out
every such equilibrium.

For nominal histories, deviation play and run-graph searches, a cover
of length n suffices for each exploration from one root. The final
frontier has no unseen successor. All remaining candidate scans use
finite lists. This bound is per exploration, not a time bound for the
entire algorithm.

The theorem assumes correct DPA/NBA recognition, matching LTL semantics,
a basis containing the goals, legal defaults and an accepted parity
certificate. It does not assert termination of external translators or
solvers. Finite enumerations and predicate decisions use classical Lean
definitions. This is a mathematical termination result for the reduction,
not executable verification of the full toolchain.

## Port automata

Algorithm2.lean takes a finite public-state controller as supplied by
Algorithm1.total_correctness. The build function enumerates reachable
rows and joint-action labels. finite_build proves exact membership and
bounded exploration. total_correctness identifies the unique prescribed
path and covers every unilateral strategy of a losing agent. recover
and preserves use a total extension on histories outside the graph.
enter and bypass relate the concrete FM.controller to parity entries
and replies. Detection uses the next public state. Invisible deviations
use the prescribed label. The proof retains the controller memory and
suspect mask. display hides memory for presentation only. Determinism
is proved before projection. The construction uses classical finite
enumerations and does not verify the Java renderer.

## RG/PG projection

Compact.lean maps each lasso position through an RG labelling and keeps
each punishment vertex. Only reachable sources contribute edges.
For visible words recording joint moves and destination IDs, exact_iff
characterizes equality of finite continuations from every reachable
representative. By criterion this requires uniform enabled labels and
no conflicting visible destinations. main_iff separately characterizes
when the prescribed move is recoverable. infinite lifts infinite runs
under stability. Without stability, guarded_iff gives exact semantics
by replaying memory from the chosen initial representative.
only_deviations assumes a fixed observation per PG vertex and a unique
visible successor on each planned RG move.

CompactTests.lean gives a finite Nash controller with alternating hidden
memory. The two deviation targets are both reachable but only one is
possible immediately. This example tests the abstract controller
interface and does not claim that a particular solver emits it.

## Resolving nondeterministic punishment entries

Choices.lean models the union in SuspectParityGame.deviationStates
and the universal Odd-winning test in DeviationSolver.hasNoLosingDeviation.
FormulaHistoryGame compares the state and the residual goals. DotWriter
uses the history and planned move when drawing HS to GS edges.
Resolve.realize implements any observation-consistent selection from
nonempty rows given injective numbering. Resolve.all_choices_nash proves
Nash for every such context selector on a safe plan with matching payoff.
The residual theorem transfers denial of a persistent loser's goal
between prefixes sharing the same full history node. Once in PG, Eve
follows the certified positional strategy. This argument permits different
entry memories and does not imply equality of projected trace languages.
It does not cover changing punishment strategies mid-play or selecting
by an unobservable action. Java correspondence is by source inspection.

## Contrastive queries

Algorithm3.total_correctness takes a validated alternative, stable RG
and PG keys and a checked solution of the filtered parity game. Only
Eve proposals are filtered. The proof derives preservation of Adam
replies and parity edge fidelity. Safe transitions are extracted using
the new winners. The NBA product filters by the full RG key. The output
controller uses a permitted move on every visit to a restricted RG key.
Each restricted Eve vertex has the prescribed proposal in the checked
table, even if it is absent from the returned port automaton.

Feasible means a legal play with all deviation entries winning in the
restricted game and an accepting NBA run obeying the RG guards. Search
succeeds iff such a play exists. Failure is relative to that search
space. No requirement forces a queried state to remain reachable.
The theorem assumes exact transition and entry indexes, finite covers,
the automata language contracts, a legal fallback and a valid parity
certificate. It does not bound external solver time.

Independent trials use only the new request. Cumulative trials commit
on success and roll back on failure. retained and reappears use stable
internal keys. session recurses on a finite list of validated queries,
assuming a total per-trial solver. Algorithm3Tests.lean uses a small
synthetic safe graph to test bypass, combined failure and rollback.

## Complexity bounds for the three algorithms

[Complexity.lean](Complexity.lean) proves 18 bounds in the CGES.Cost namespace.
The default Lake build checks the proofs, and Check.lean reports their axiom dependencies in CI.

- **Synthesis** bounds run graph transitions, mask and product counts, suspect scans, BFS visits, stored cycle entries and payoff batches.
- **Port automata** bounds the number of emitted ports and two-step paths under a positional response.
- **Queries** bounds the length of the rule list and the work of copying trial rules. Starting with no rules, the model charges one entry per independent request and at most k(k+1)/2 entries across k cumulative requests. The latter bound is attained when all trials succeed and the entire list is copied.

The bounds count entries and operations under the hypotheses in each theorem.
Java copies only the affected map. JVM allocation, hashing, translation and external solver runtimes require separate cost estimates.
