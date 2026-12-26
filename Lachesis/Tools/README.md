# The tools

Nothing here is trusted. The checker searches a litmus test's runs for what the model allows, and every run a verdict rests on is handed to a check proved against the model's own definitions. Run the executables from `Lachesis/`.

## `evtchk`: litmus tests against the model

`lake exe evtchk FILE...` reads each `.litmus` file with the front end and decides it in two steps.

1. **The search** ([Search.lean](Search.lean), [Check.lean](Check.lean)) runs the thread step over the test's threads, trying only the values the test itself writes, and judges each execution it builds with the checker, which restates the model's relations over numbers. It looks for the test's outcome, for faults, for a thread left with no valid step and for hangs. For undefinedness alone it also grows effects past failed steps. It tries fall-through, the successors of other steps of the same line seen while replaying a run, those a branch or other step taking nothing from outside the thread reaches with its operands given the test's values, and the test's values in the registers the line writes; once a thread has failed, a copy also stops where the others can only wait.
2. **The check** ([Cert.lean](Cert.lean)) takes each run the verdict rests on, replays its choices through `Valid` and its failed lines through `Fails`, and decides the model's own definitions on the execution they make. A yes is a theorem about the model, given that Lean compiles the check correctly, as with `native_decide`: `Cert.admits` (complete runs with an admitted execution showing the outcome) or `Cert.not_safe` (`¬Prog.Safe`, by something wrong, a fault at the end, or a hang), or `Cert.undefined_of_failure` (`Prog.Undefined`, [Issued.lean](Issued.lean): an admitted execution of what the threads issue has a failed line).

Each file gets one line: its mark, the file, its expectation, the verdict, the search's size and time, the check's word, and last `model HASH`, naming the model and front end `evtchk` was built from; where it runs in a package folder whose sources differ, the line says so. `--version` prints the hash alone.

- **Verdict** ([Runner.lean](Runner.lean), `markOf`): the program is `bad [faults]` (`race`, `undefined`, `hang` and the others), `clean`, or, where the search was not exhaustive, `no fault found`; the outcome is `outcome admitted`, `outcome forbidden` or `outcome not found`. `UNDECIDED` in front means the search left the expectation open; `search stopped at the witness` means it stopped once it had found what the mark needs; a reason in parentheses says why the search was not exhaustive. `clean` and `outcome forbidden` mean that the search found no such run.
- **Mark** (`judge`): `PASS` or `FAIL` against the expectation, a `bad` one naming fault kinds (`bad [hang]`) passing only where the verdict shows each; `MISS` where the model admits an outcome marked `forbidden`, or finds bad a program marked `clean`, which costs completeness, not soundness; `REFUSED` where the front end refuses the program by name (`REFUSED-MISS` if the test expects a forbidden outcome or a clean program); `NOTCOV` where it does not cover it, or where the `expect` line names a departure `SURFACE.md` does not list. An undecided verdict is a failure.
- **Check** ([Main.lean](Main.lean)): `checked`, every part of the verdict stands on a run the check accepted; `unchecked`, some part stands on a run the check could not decide, with the reason (past its time limit, a stuck step it does not decide, a Tensor Memory grant or free whose cells the search leaves out, or no run handed over); `refused`, the check rejected every run for some part, which then leaves the verdict before the mark is given; `-`, nothing needed checking.

`--audit` ([Audit.lean](Audit.lean)) covers the other direction: on the checker's candidate executions it decides the model's definitions and reports wherever the model says yes and the checker no, the side a `forbidden` or `clean` verdict rests on. `--time S` stops the search after `S` seconds, and `--full` runs the full search instead of stopping once the mark is decided. Given a `.ptx` file, `evtchk` only decodes it, printing `DECODED`, `REFUSED` or `NOTCOV`.

## `evtrun`: a kernel run in the model

`lake exe evtrun KERNEL.ptx LAUNCH.json` ([Run.lean](Run.lean) gives the launch's format) walks one cluster of a kernel's launch along one schedule ([Walk.lean](Walk.lean)), each line by the model's own `step`, and prints how it ended: `DONE`, `WRONG` with the first line that has no step, fails or is undefined on what it read, `STUCK` or `POLLS` with who waits for what, or `TIME`; then the lines that no thread executed. It judges no race, no other schedule and no line that the launch does not come to.


## `decode_kernel`: a text's decoding, proved by Lean's kernel

A proof about a kernel starts from what the front end decodes its text to. In a file of the proof,

```
def text : String := include_str "kernel.ptx"
decode_kernel text
```

proves it once, without `native_decide` ([Decode/Command.lean](Decode/Command.lean)): `text.decoded : decodeKernelText text = .ok text.program`, and `text.body : text.program.body = (List.range n).map text.line`, where `text.line i` reduces in a few steps. The program's other fields are literals. With `dependent` after the name, the text is read as one of several launches' (`LaunchesClaim`).

How it stays cheap. The trusted decoder does the same work again and again: a text's statements have few *shapes* (an opcode, and the kinds of words its operands hold; some dozens to 300 a text). The kernel runs the trusted reader itself once a shape, with the words, the registers' ids and numbers and the literals' values as variables; what the reader asks of them (what a name stands for, a literal's value, a register's number) are the hypotheses of the shape's theorem ([Decode/Shape.lean](Decode/Shape.lean)), and a statement is an instance. So a change of a form (`Front/Compute.lean`, `Memory.lean`, `Async.lean`, `Table.lean`) asks nothing here, while one of the readers around them (`readBody`, `codeOf`, `topsOf`, `decodeKernelText`) may break a lemma. Names in a declared range (`%r<2085>`) are found without expanding it, each register's number comes from one finished table, and theorems proved once ([Decode/Whole.lean](Decode/Whole.lean)) join the parts. The compiled decoder only proposes.

## The litmus file format

The format is documented in [Runner.lean](Runner.lean)'s module comment, and the tests themselves in [litmus/README.md](../../litmus/README.md).

## Other modules

[Extend.lean](Extend.lean) and [ExtendRel.lean](ExtendRel.lean) carry the check's judgments from an execution over the locations a run touches to every location; [Exact.lean](Exact.lean) shows why the search's reductions change no verdict, some steps proved and the rest argued in its comment; [ApproxCheck.lean](ApproxCheck.lean) gives the check its witnesses for approximate results, and [ApproxMono.lean](ApproxMono.lean) proves that rounding to nearest into `.f32` is monotone, a lemma the decided programs on approximations use.

