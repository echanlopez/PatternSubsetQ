(* ::Package:: *)

(* Tests of the paclet EChanLopez/PatternSubsetQ. Run with TestReport["PatternSubsetQ.wlt"] in a fresh kernel. *)

If[PacletFind["EChanLopez/PatternSubsetQ"] === {}, PacletDirectoryLoad[ParentDirectory[DirectoryName[$TestFileName]]]];

(* Loading the package. The paclet is found and its 5 public functions are defined. *)
VerificationTest[
  Needs["EChanLopez`PatternSubsetQ`"]; Length[Names["EChanLopez`PatternSubsetQ`*"]],
  5,
  TestID -> "Load-PublicSymbols"
]

(* Every atom with head Real satisfies NumberQ, and 5 refutes the converse. *)
VerificationTest[
  {PatternSubsetQ[A_Real, B_?NumberQ], PatternSubsetQ[B_?NumberQ, A_Real, "Certificate"][[{"Result", "Witness"}]]},
  {True, <|"Result" -> False, "Witness" -> HoldComplete[5]|>},
  TestID -> "Inclusion-RealNumberQ"
]

(* Real[2] matches _Real and is not a number, but it is not canonical; _Real?NumberQ excludes it explicitly. *)
VerificationTest[
  {MatchQ[Real[2], _Real], MatchQ[Real[2], _?NumberQ], MatchQ[Real[2], _Real?NumberQ], PatternSubsetQ[_Real, _Real?NumberQ]},
  {True, False, False, True},
  TestID -> "Universe-StrictReading"
]

(* Every canonical expression is a symbol, a string, a number or a normal expression. *)
VerificationTest[
  PatternSubsetQ[_, _Symbol | _String | _?NumberQ | _[___]],
  True,
  TestID -> "Universe-Shape"
]

(* Every number is exact or inexact, although neither alternative contains all numbers. *)
VerificationTest[
  PatternSubsetQ[_?NumberQ, _?ExactNumberQ | _?InexactNumberQ],
  True,
  TestID -> "Atoms-Split"
]

(* The parts of rationals are integers, and an integer real part makes a complex number exact. *)
VerificationTest[
  {PatternSubsetQ[Rational[_, _], Rational[_Integer, _Integer]], PatternSubsetQ[Complex[_Integer, _], _?ExactNumberQ]},
  {True, True},
  TestID -> "Atoms-Parts"
]

(* The only numbers that are neither exact nor real are inexact complex numbers. *)
VerificationTest[
  PatternSubsetQ[_?NumberQ, _?ExactNumberQ | _Real, "Certificate"]["Witness"],
  HoldComplete @@ {Complex[0.5, 0.5]},
  TestID -> "Atoms-InexactComplex"
]

(* A fresh string is found however many strings the patterns contain. *)
VerificationTest[
  PatternSubsetQ[_String, Alternatives @@ Join[CharacterRange["a", "z"], Table["s" <> ToString[k], {k, 100}]], "Certificate"]["Witness"],
  HoldComplete["s101"],
  TestID -> "Atoms-FreshString"
]

(* Except reverses inclusion; f[] separates the converse. *)
VerificationTest[
  {PatternSubsetQ[Except[f[___]], Except[f[__]]], PatternSubsetQ[Except[f[__]], Except[f[___]], "Certificate"]["Witness"]},
  {True, HoldComplete[f[]]},
  TestID -> "Except-Antitone"
]

(* Sequences of quadruples are sequences of pairs, but not conversely. *)
VerificationTest[
  {PatternSubsetQ[f[PatternSequence[_, _, _, _] ..], f[PatternSequence[_, _] ..]], PatternSubsetQ[f[PatternSequence[_, _] ..], f[PatternSequence[_, _, _, _] ..]]},
  {True, False},
  TestID -> "Sequences-Parity"
]

(* Repeated[a, 0] and a range with a larger lower bound match nothing. *)
VerificationTest[
  {PatternSubsetQ[f[a], f[Repeated[a, 0]]], PatternSubsetQ[f[a, a, a], f[Repeated[a, {3, 1}]]]},
  {False, False},
  TestID -> "Sequences-EmptyRange"
]

(* A blank accepts a missing argument whatever the default; other patterns need a matching default. *)
VerificationTest[
  {PatternSubsetQ[Verbatim[f[]], f[Optional[_Integer, "a"]]], PatternSubsetQ[f[Optional[b, 0]], f[___], "Certificate"]["Detail"], PatternSubsetQ[Verbatim[f["b"]], f[Optional[_Integer | _String, a], _String]]},
  {True, "OptionalDependsOnDefault", Indeterminate},
  TestID -> "Optional-Default"
]

(* A repeated name, also in a head or inside Repeated, is not supported; one use in each alternative is. *)
VerificationTest[
  {PatternSubsetQ[f[x_, x_], f[__], "Certificate"]["Detail"], PatternSubsetQ[f[_], x_[x_], "Certificate"]["Detail"], PatternSubsetQ[f[_, _], f[x_ ..], "Certificate"]["Detail"], PatternSubsetQ[f[x_] | g[x_], _[_]]},
  {"RepeatedPatternNames", "RepeatedPatternNames", "PatternNameInsideRepeated", True},
  TestID -> "Names-Linear"
]

(* Heads with Orderless are rejected, also inside HoldPattern. *)
VerificationTest[
  PatternSubsetQ[HoldPattern[Plus][_Symbol, _Integer], _[_Symbol, _Integer], "Certificate"]["Detail"],
  "HeadWithFlatOrderlessOrOneIdentity",
  TestID -> "Heads-Orderless"
]

(* Tests, conditions, tests in heads and held defaults of the user are never evaluated. *)
VerificationTest[
  Module[{n = 0, t, c, d}, t[_] := (n++; True); c := (n++; True); d[] := (n++; 5);
   {PatternSubsetQ[_Real, _?t], PatternSubsetQ[_Integer /; c, _String], PatternSubsetQ[f[1], (_?t)[2]],
    PatternSubsetQ[HoldPattern[f[Optional[_?NumberQ, d[]]]], f[___]], n}],
  {Indeterminate, Indeterminate, False, Indeterminate, 0},
  TestID -> "Opaque-NeverEvaluated"
]

(* Except[Except[p]] keeps the polarity of an opaque test. *)
VerificationTest[
  Module[{t}, {PatternSubsetQ[Except[Except[_Integer?t]], _Integer], PatternSubsetQ[_Integer, Except[Except[_Integer?t]]]}],
  {True, Indeterminate},
  TestID -> "Opaque-Polarity"
]

(* No counterexample is certified if its head has definitions, also in a compound head. *)
VerificationTest[
  Module[{q}, q[1] = 2; PatternSubsetQ[HoldPattern[q[1][_]], HoldPattern[q[1][_String]], "Certificate"]["Reason"]],
  "WitnessNotCertified",
  TestID -> "Witness-Definitions"
]

(* If the automaton disagrees with MatchQ, no answer is given. The disagreement is simulated by altering an internal function. *)
VerificationTest[
  Block[{EChanLopez`PatternSubsetQ`Private`psqHeadKey}, EChanLopez`PatternSubsetQ`Private`psqHeadKey[_] := HoldComplete[Real];
   PatternSubsetQ[_?NumberQ, _Real, "Certificate"][[{"Result", "Reason"}]]],
  <|"Result" -> Indeterminate, "Reason" -> "InternalCheckFailed"|>,
  TestID -> "CrossCheck-AlteredKernel"
]

(* A tiny time limit gives Indeterminate with its reason. *)
VerificationTest[
  PatternSubsetQ[f[PatternSequence[_, _, _] ..], f[PatternSequence[_, _] ..], "Certificate", TimeConstraint -> 0.0001]["Reason"],
  "ResourceLimit",
  TestID -> "Options-TimeConstraint"
]

(* An unknown property issues a message. *)
VerificationTest[
  PatternSubsetQ[_, _, "Foo"],
  HoldPattern[PatternSubsetQ[_, _, "Foo"]],
  {PatternSubsetQ::prop},
  SameTest -> MatchQ,
  TestID -> "Messages-Property"
]

(* Integers and strings are disjoint; 5 is an integer that satisfies NumberQ. *)
VerificationTest[
  {PatternDisjointQ[_Integer, _String], PatternDisjointQ[_Integer, _?NumberQ, "Certificate"]["Witness"]},
  {True, HoldComplete[5]},
  TestID -> "Disjoint-Basic"
]

(* The second rule is covered by the first one, although the kernel keeps both definitions in this order. *)
VerificationTest[
  ClearAll[emit]; emit[x_?NumberQ] := num[x]; emit[r_Rational] := frac[r]; emit[s_Symbol] := var[s];
  {Length[DownValues[emit]], RuleAudit[emit]["Unreachable"], RuleAudit[emit]["Rules"][[2, "CoveredBy"]], Length[PruneRules[emit]], Length[DownValues[emit]]},
  {3, {2}, {1}, 2, 3},
  TestID -> "Audit-Unreachable"
]

(* A rule can be covered by several rules together and by none of them alone. *)
VerificationTest[
  RuleAudit[{_Integer | _Rational -> 1, _Complex -> 2, _?ExactNumberQ -> 3, _ -> 4}][["Rules", 3, "CoveredBy"]],
  {1, 2},
  TestID -> "Audit-UnionCover"
]

(* CoveredBy contains no superfluous rule. *)
VerificationTest[
  RuleAudit[{_String -> 0, _?NumberQ -> 1, _Integer -> 2}][["Rules", 3, "CoveredBy"]],
  {2},
  TestID -> "Audit-MinimalCover"
]

(* The missing case mul[x] of the domain is found; adding a rule for it makes the list exhaustive. *)
VerificationTest[
  Module[{r = {_?NumberQ -> 1, add[__] -> 2, mul[_, __] -> 3}, d = _?NumberQ | add[__] | mul[__], a},
   a = RuleAudit[r, d]; {a["Exhaustive"], MatchQ[a["Uncovered"], HoldComplete[mul[_]]], RuleAudit[Append[r, mul[_] -> 4], d]["Exhaustive"]}],
  {False, True, True},
  TestID -> "Audit-Exhaustive"
]

(* A rule with a condition covers nothing, and neither it nor a rule whose cases it may take is declared reachable without evaluating the condition. The third rule is covered by the second. *)
VerificationTest[
  RuleAudit[{x_Integer :> 1 /; x > 0, _Integer -> 2, _Integer -> 3}]["Rules"][[All, "Status"]],
  {"Undecided", "Undecided", "Unreachable"},
  TestID -> "Audit-Conditions"
]

(* Each witness is handled by its own rule. *)
VerificationTest[
  Module[{r = {_?NumberQ -> 1, f[_] -> 2, f[__] -> 3, _ -> 4}},
   Replace[First[#], r] & /@ RuleAudit[r]["Rules"][[All, "Witness"]]],
  {1, 2, 3, 4},
  TestID -> "Audit-Witness"
]

(* Pairwise disjoint rules can be reordered; overlapping rules are listed with a common match. *)
VerificationTest[
  {RuleAudit[{_Integer -> 1, _String -> 2, f[_] -> 3}]["OrderIndependent"], RuleAudit[{_Integer -> 1, _?NumberQ -> 2}]["Overlaps"]},
  {True, {<|"Rules" -> {1, 2}, "Witness" -> HoldComplete[5]|>}},
  TestID -> "Audit-Order"
]

(* An unsupported earlier rule never supports a proof, and its possible matches are checked on the witness. *)
VerificationTest[
  RuleAudit[{f[x_, x_] -> 1, f[_, _] -> 2, f[_] -> 3}]["Rules"][[All, "Status"]],
  {"Undecided", "Undecided", "Reachable"},
  TestID -> "Audit-UnsupportedRule"
]

(* Pruning keeps the result of every canonical expression of the sample. *)
VerificationTest[
  Module[{r = {_Integer -> 1, f[_, _] -> 2, _?NumberQ -> 3, _Rational -> 4, f[_Integer, _] -> 5}, s = {1, 1/2, 2.5, "a", b, f[1, 2], f[b, 1], f[1]}},
   {Length[PruneRules[r]], Replace[#, r] & /@ s === (Replace[#, PruneRules[r]] & /@ s)}],
  {3, True},
  TestID -> "Prune-Semantics"
]

(* Outside the canonical universe pruning can change a result: Real[2] is handled only by the pruned rule. *)
VerificationTest[
  Module[{r = {_?NumberQ -> 1, _Real -> 2}}, {Replace[Real[2], r], Replace[Real[2], PruneRules[r]]}],
  {2, Real[2]},
  TestID -> "Prune-NonCanonical"
]

(* Symbols with Orderless are not audited. *)
VerificationTest[
  ClearAll[h]; SetAttributes[h, Orderless]; h[_] := 1; RuleAudit[h],
  HoldPattern[RuleAudit[h]],
  {RuleAudit::attr},
  SameTest -> MatchQ,
  TestID -> "Audit-Attributes"
]

(* The plot is a Graphics object, also from a computed audit. *)
VerificationTest[
  Module[{r = {_?NumberQ -> 1, _Integer -> 2}}, {Head[RuleAuditPlot[r, _]], Head[RuleAuditPlot[RuleAudit[r]]]}],
  {Graphics, Graphics},
  TestID -> "Plot-Head"
]

