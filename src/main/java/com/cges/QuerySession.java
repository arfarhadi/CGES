package com.cges;

import com.cges.algorithm.RunGraphSolver;
import com.cges.graph.RunGraph;
import com.cges.model.Move;
import com.cges.output.DotFormatted;
import com.cges.output.DotWriter;
import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Comparator;
import java.util.function.Function;
import java.util.stream.Collectors;
import java.util.stream.Stream;

/** Each choice is evaluated against the original solution for this payoff. */
final class QuerySession {
    private final BufferedReader input = new BufferedReader(new InputStreamReader(System.in));
    private final Path directory;
    private final RunGraphSolver.LassoSolver solver;
    private int payoff;

    QuerySession(Path directory, RunGraphSolver.LassoSolver solver) throws IOException {
        Files.createDirectories(directory);
        this.directory = Files.createTempDirectory(directory, "cges-");
        this.solver = solver;
    }

    private <S> DotWriter.PortStates<S> write(GameSolution<S> solution, int attempt) throws IOException {
        Path path = directory.resolve("solution-" + payoff + "-" + attempt + ".dot");
        try (var out = new PrintStream(Files.newOutputStream(path))) {
            var states = DotWriter.writeIndexedSolution(solution, solution.suspectGame().historyGame().concurrentGame(), out);
            if (out.checkError()) {
                throw new IOException("Cannot write " + path);
            }
            System.err.println("Port automaton: " + path);
            return states;
        }
    }


    <S> boolean explore(GameSolution<S> original) throws IOException {
        payoff++;
        var graph = original.runGraph();
        var strategy = original.strategy();
        System.err.println("Payoff " + original.assignment().format(graph.suspectGame().historyGame().concurrentGame().agents()));
        var states = write(original, 0);
        int attempt = 0;
        while (true) {
            System.err.println("Original states " + states.runs().keySet() + " " + states.punishments().keySet());
            System.err.print("State ID, next or quit > ");
            String id = input.readLine();
            if (id == null || id.strip().equals("quit")) {
                return false;
            }
            id = id.strip();
            if (id.equals("next")) {
                return true;
            }
            var run = states.runs().get(id);
            var eve = states.punishments().get(id);
            Move main;
            Stream<Move> candidates;
            Function<Move, RunGraph<S>> restrict;
            if (run != null) {
                main = strategy.moves().get(run);
                var destinations = graph.successors(run).stream().map(RunGraph.RunState::historyState)
                                .collect(Collectors.toSet());
                candidates = graph.safeTransitions(run).filter(t -> destinations.contains(t.destination()))
                                .map(t -> t.move());
                restrict = move -> graph.restrict(run, move);
            } else if (eve != null) {
                main = strategy.punishmentStrategy().move(eve).adam().move();
                candidates = graph.deviationStrategy().proposals(eve);
                restrict = move -> graph.restrict(eve, move);
            } else {
                System.err.println("Unknown state");
                continue;
            }
            var choices = candidates.distinct().filter(m -> !main.equals(m))
                            .sorted(Comparator.comparing(DotFormatted::toDotString)).toList();
            System.err.println("Main move: " + DotFormatted.toDotString(main));
            if (choices.isEmpty()) {
                System.err.println("No alternative moves");
                continue;
            }
            for (int i = 0; i < choices.size(); i++) {
                System.err.println((i + 1) + ") " + DotFormatted.toDotString(choices.get(i)));
            }
            System.err.print("Move number or Enter to cancel > ");
            String line = input.readLine();
            if (line == null || line.strip().equals("quit")) {
                return false;
            }
            if (line.isBlank()) {
                continue;
            }
            int index;
            try {
                index = Integer.parseInt(line.strip());
            } catch (NumberFormatException e) {
                index = 0;
            }
            if (index < 1 || index > choices.size()) {
                System.err.println("Invalid move number");
                continue;
            }
            var modified = restrict.apply(choices.get(index - 1));
            var result = RunGraphSolver.solve(modified, solver);
            if (result.isPresent()) {
                write(new GameSolution<>(original.suspectGame(), modified, original.assignment(), result.get()), ++attempt);
            } else {
                System.err.println("No equilibrium for this payoff under the restriction");
            }
        }
    }
}
