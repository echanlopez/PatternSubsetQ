(* ::Package:: *)

(* EChanLopez/PatternSubsetQ
   Certified inclusion of Wolfram Language patterns, and an audit of rule lists and definitions built on it.
   Author: E. Chan-L\[OAcute]pez. License: MIT. *)

BeginPackage["EChanLopez`PatternSubsetQ`"];

PatternSubsetQ::usage = "PatternSubsetQ[patt1, patt2] gives True if every canonical expression that matches patt1 also matches patt2, False if a verified counterexample exists, and Indeterminate otherwise.
PatternSubsetQ[patt1, patt2, \"Certificate\"] gives an Association with the result, the method and the held counterexample.";
PatternDisjointQ::usage = "PatternDisjointQ[patt1, patt2] gives True if no canonical expression matches both patt1 and patt2, False if a verified common match exists, and Indeterminate otherwise.
PatternDisjointQ[patt1, patt2, \"Certificate\"] gives an Association with the result, the method and the held common match.";
RuleAudit::usage = "RuleAudit[{rule1, rule2, ...}] finds the rules that can never be used, a witness for each of the others, and the pairs of rules whose order matters.
RuleAudit[rules, domain] also determines whether every canonical expression that matches domain is handled by some rule.
RuleAudit[f] and RuleAudit[f, {patt1, patt2, ...}] audit the definitions of the symbol f for arguments that match the patti.";
PruneRules::usage = "PruneRules[{rule1, rule2, ...}] removes the rules that are proved unreachable.
PruneRules[f] gives the definitions of the symbol f without the unreachable ones; f is not changed.";
RuleAuditPlot::usage = "RuleAuditPlot[rules], RuleAuditPlot[rules, domain] and RuleAuditPlot[audit] draw the result of RuleAudit.";

Begin["`Private`"];

(* ::Section:: *)
(* Public function PatternSubsetQ *)

PatternSubsetQ::prop = "`1` is not a known property; the only property is \"Certificate\".";
PatternSubsetQ::tcon = "The value `1` of TimeConstraint should be a positive number or Infinity.";
Options[PatternSubsetQ] = {TimeConstraint -> 10};
PatternSubsetQ[pA_, pB_, opts : OptionsPattern[]] :=
  With[{r = psqRun[HoldComplete[pA], HoldComplete[pB], OptionValue[TimeConstraint]]},
   r["Result"] /; AssociationQ[r]];
PatternSubsetQ[pA_, pB_, "Certificate", opts : OptionsPattern[]] :=
  With[{r = psqRun[HoldComplete[pA], HoldComplete[pB], OptionValue[TimeConstraint]]},
   r /; AssociationQ[r]];
PatternSubsetQ[pA_, pB_, prop : Except["Certificate" | _Rule | _RuleDelayed], OptionsPattern[]] :=
  Null /; (Message[PatternSubsetQ::prop, prop]; False);
PatternSubsetQ[args___] := Null /; (CheckArguments[PatternSubsetQ[args], {2, 3}]; False);

(* ::Section:: *)
(* Atoms, certified tests and heads *)

SetAttributes[psqAtomQ, HoldAllComplete];
psqAtomQ[x_] := AtomQ[Unevaluated[x]];
psqUnsup[r_] := Throw[r, "PSQUnsupported"];
psqCertName[HoldComplete[IntegerQ]] := "IntegerQ";
psqCertName[HoldComplete[StringQ]] := "StringQ";
psqCertName[HoldComplete[NumberQ]] := "NumberQ";
psqCertName[HoldComplete[ExactNumberQ]] := "ExactNumberQ";
psqCertName[HoldComplete[InexactNumberQ]] := "InexactNumberQ";
psqCertName[_] := None;
psqCertified = <|"IntegerQ" -> {"Int"}, "StringQ" -> {"Str"},
   "NumberQ" -> {"Int", "Rat", "Real", "CpxE", "CpxI"}, "ExactNumberQ" -> {"Int", "Rat", "CpxE"},
   "InexactNumberQ" -> {"Real", "CpxI"}|>;
psqPatternHeads = List @@ (HoldComplete /@ HoldComplete[Pattern, Blank, BlankSequence, BlankNullSequence,
      Alternatives, Except, PatternTest, Condition, Verbatim, HoldPattern, Optional, Repeated, RepeatedNull,
      PatternSequence, OrderlessPatternSequence, Longest, Shortest, KeyValuePattern, OptionsPattern, Default]);
psqSpecialKeys = {HoldComplete[Integer], HoldComplete[Real], HoldComplete[String], HoldComplete[Rational], HoldComplete[Complex]};
psqPatternHeadQ[hh_HoldComplete] := AnyTrue[psqPatternHeads, SameQ[#, hh] &];
psqHeadSymbols[hp_HoldComplete] := Replace[hp, {
    HoldComplete[s_Symbol] :> {HoldComplete[s]},
    HoldComplete[(Verbatim[HoldPattern] | Verbatim[Verbatim])[q_]] :> psqHeadSymbols[HoldComplete[q]],
    HoldComplete[Verbatim[Pattern][_Symbol, q_]] :> psqHeadSymbols[HoldComplete[q]],
    HoldComplete[Verbatim[Alternatives][qs___]] :> Join @@ (psqHeadSymbols /@ psqParts[HoldComplete[qs]]),
    _ :> {}}];
psqCheckHead[hp_HoldComplete] := If[AnyTrue[psqHeadSymbols[hp],
    Function[hs, Intersection[Attributes @@ hs, {Flat, Orderless, OneIdentity}] =!= {}]],
   psqUnsup["HeadWithFlatOrderlessOrOneIdentity"]];
psqPredicatesIntact[] := AllTrue[{IntegerQ, StringQ, NumberQ, ExactNumberQ, InexactNumberQ, MatchQ},
   DownValues[#] === {} && UpValues[#] === {} &];

(* ::Section:: *)
(* Translation of patterns *)

psqReg[ast_] := Lookup[psqIndex, Key[ast], (psqPats = Append[psqPats, ast]; psqIndex[ast] = Length[psqPats])];
psqNode[hid_Integer, seq_] := With[{id = psqReg[{"Node", hid, seq}]},
   If[! MemberQ[psqNodeIds, id], AppendTo[psqNodeIds, id]]; id];
psqParts[HoldComplete[args___]] := List @@ (HoldComplete /@ HoldComplete[args]);
psqOpaqueBody[q_HoldComplete, pol_, mode_] := If[(mode === "P") === (pol === 1), psqTr[q, pol, mode], psqReg[{"None"}]];
psqTr[hp_HoldComplete, pol_, mode_] := Replace[hp, {
    HoldComplete[Verbatim[Pattern][_Symbol, q_]] :> psqTr[HoldComplete[q], pol, mode],
    HoldComplete[Verbatim[Blank][]] :> psqReg[{"Any"}],
    HoldComplete[Verbatim[Blank][h_Symbol]] :> psqReg[{"BlankH", HoldComplete[h]}],
    HoldComplete[Verbatim[HoldPattern][q_]] :> psqTr[HoldComplete[q], pol, mode],
    HoldComplete[Verbatim[Alternatives][qs___]] :> psqReg[{"Or", Union[psqTr[#, pol, mode] & /@ psqParts[HoldComplete[qs]]]}],
    HoldComplete[Verbatim[Except][c_]] :> psqReg[{"Not", psqTr[HoldComplete[c], -pol, mode]}],
    HoldComplete[Verbatim[Except][c_, q_]] :> psqReg[{"And", Union[{psqTr[HoldComplete[q], pol, mode], psqReg[{"Not", psqTr[HoldComplete[c], -pol, mode]}]}]}],
    HoldComplete[Verbatim[PatternTest][q_, t_]] :> With[{nm = psqCertName[HoldComplete[t]]},
      If[nm =!= None, psqReg[{"And", Union[{psqTr[HoldComplete[q], pol, mode], psqReg[{"Pred", nm}]}]}],
       psqOpaqueBody[HoldComplete[q], pol, mode]]],
    HoldComplete[Verbatim[Condition][q_, _]] :> psqOpaqueBody[HoldComplete[q], pol, mode],
    HoldComplete[Verbatim[Verbatim][e_]] :> psqLit[HoldComplete[e]],
    HoldComplete[a_?psqAtomQ] :> psqLit[HoldComplete[a]],
    HoldComplete[h_[args___]] :> psqCompound[HoldComplete[h], HoldComplete[args], pol, mode]}];
psqCheckNumericNames[HoldComplete[s_Symbol], _] /; ! MemberQ[{HoldComplete[Rational], HoldComplete[Complex]}, HoldComplete[s]] := Null;
psqCheckNumericNames[_, ha_HoldComplete] := If[
   ! FreeQ[Cases[ha /. Verbatim[Verbatim][_] -> Null, Verbatim[Alternatives][qs__] :> HoldComplete[qs], {1, Infinity}, Heads -> True],
     Verbatim[Pattern][_Symbol, _]], psqUnsup["PatternNameInAlternativesOfNumber"]];
psqCompound[hh_HoldComplete, ha_HoldComplete, pol_, mode_] := (
   If[psqPatternHeadQ[hh], psqUnsup["UnsupportedPatternConstruct"]];
   psqCheckHead[hh]; psqCheckNumericNames[hh, ha];
   With[{hid = psqTr[hh, pol, mode]}, psqNode[hid, {"Seq", psqTrS[#, pol, mode, "Top"] & /@ psqParts[ha]}]]);
psqLit[hp_HoldComplete] := Replace[hp, {
    HoldComplete[a_Integer?psqAtomQ] :> psqReg[{"Lit", HoldComplete[a]}],
    HoldComplete[a_String?psqAtomQ] :> psqReg[{"Lit", HoldComplete[a]}],
    HoldComplete[a_Symbol] :> psqReg[{"Lit", HoldComplete[a]}],
    HoldComplete[a_Rational?psqAtomQ] :> psqNumNode[HoldComplete[Rational], {Numerator[a], Denominator[a]}],
    HoldComplete[a_Complex?psqAtomQ] :> If[ExactNumberQ[a], psqNumNode[HoldComplete[Complex], {Re[a], Im[a]}], psqUnsup["InexactLiteral"]],
    HoldComplete[_Real?psqAtomQ] :> psqUnsup["InexactLiteral"],
    HoldComplete[_?psqAtomQ] :> psqUnsup["RawAtomLiteral"],
    HoldComplete[h_[args___]] :> (psqCheckHead[HoldComplete[h]];
      With[{hid = psqLit[HoldComplete[h]]}, psqNode[hid, {"Seq", {"Elem", psqLit[#]} & /@ psqParts[HoldComplete[args]]}]])}];
psqNumNode[hh_HoldComplete, parts_List] := With[{hid = psqReg[{"Lit", hh}]},
   psqNode[hid, {"Seq", {"Elem", psqLit[HoldComplete @@ {#}]} & /@ parts}]];

(* ::Section:: *)
(* Sequence patterns *)

psqPlainBlankQ[hp_HoldComplete] := Replace[hp, {
    HoldComplete[Verbatim[Blank][] | Verbatim[Blank][_Symbol]] :> True,
    HoldComplete[(Verbatim[Pattern][_Symbol, q_]) | (Verbatim[HoldPattern][q_])] :> psqPlainBlankQ[HoldComplete[q]],
    _ :> False}];
psqDefaultMatchesQ[q_HoldComplete, d_HoldComplete] := psqOpaqueList[q] === {} && psqCertifiedQ[d] &&
   Replace[{d, q}, {HoldComplete[dd_], HoldComplete[qq_]} :> TrueQ[Quiet[MatchQ[Unevaluated[dd], qq]]]];
psqRep[r_, m_, n_, pol_, mode_] := If[m > n, {"Alt", {}}, {"Rep", psqTrS[r, pol, mode, "Nested"], m, n}];
psqTrS[hp_HoldComplete, pol_, mode_, ctx_] := Replace[hp, {
    HoldComplete[Verbatim[PatternTest][Verbatim[Pattern][_Symbol, q : (Verbatim[BlankSequence] | Verbatim[BlankNullSequence])[___]], t_]] :>
     psqSeqTest[HoldComplete[q], HoldComplete[t], pol, mode],
    HoldComplete[Verbatim[Pattern][_Symbol, q_]] :> psqTrS[HoldComplete[q], pol, mode, "Nested"],
    HoldComplete[Verbatim[HoldPattern][q_]] :> psqTrS[HoldComplete[q], pol, mode, ctx],
    HoldComplete[Verbatim[BlankSequence][]] :> {"Rep", {"Elem", psqReg[{"Any"}]}, 1, Infinity},
    HoldComplete[Verbatim[BlankSequence][h_Symbol]] :> {"Rep", {"Elem", psqReg[{"BlankH", HoldComplete[h]}]}, 1, Infinity},
    HoldComplete[Verbatim[BlankNullSequence][]] :> {"Rep", {"Elem", psqReg[{"Any"}]}, 0, Infinity},
    HoldComplete[Verbatim[BlankNullSequence][h_Symbol]] :> {"Rep", {"Elem", psqReg[{"BlankH", HoldComplete[h]}]}, 0, Infinity},
    HoldComplete[Verbatim[PatternTest][q : (Verbatim[BlankSequence] | Verbatim[BlankNullSequence])[___], t_]] :>
     psqSeqTest[HoldComplete[q], HoldComplete[t], pol, mode],
    HoldComplete[Verbatim[Repeated][r_]] :> psqRep[HoldComplete[r], 1, Infinity, pol, mode],
    HoldComplete[Verbatim[Repeated][r_, n_Integer?NonNegative]] :> psqRep[HoldComplete[r], 1, n, pol, mode],
    HoldComplete[Verbatim[Repeated][r_, {n_Integer?NonNegative}]] :> psqRep[HoldComplete[r], n, n, pol, mode],
    HoldComplete[Verbatim[Repeated][r_, {m_Integer?NonNegative, n : (_Integer?NonNegative | Infinity)}]] :> psqRep[HoldComplete[r], m, n, pol, mode],
    HoldComplete[Verbatim[RepeatedNull][r_]] :> psqRep[HoldComplete[r], 0, Infinity, pol, mode],
    HoldComplete[Verbatim[RepeatedNull][r_, n_Integer?NonNegative]] :> psqRep[HoldComplete[r], 0, n, pol, mode],
    HoldComplete[Verbatim[RepeatedNull][r_, {n_Integer?NonNegative}]] :> psqRep[HoldComplete[r], n, n, pol, mode],
    HoldComplete[Verbatim[RepeatedNull][r_, {m_Integer?NonNegative, n : (_Integer?NonNegative | Infinity)}]] :> psqRep[HoldComplete[r], m, n, pol, mode],
    HoldComplete[Verbatim[PatternSequence][qs___]] :> {"Seq", psqTrS[#, pol, mode, ctx] & /@ psqParts[HoldComplete[qs]]},
    HoldComplete[Verbatim[Optional][q_, d_]] :> Which[
      ctx =!= "Top", psqUnsup["OptionalNotDirectArgument"],
      psqPlainBlankQ[HoldComplete[q]] || psqDefaultMatchesQ[HoldComplete[q], HoldComplete[d]],
      {"Alt", {{"Elem", psqTr[HoldComplete[q], pol, mode]}, {"Seq", {}}}},
      True, psqUnsup["OptionalDependsOnDefault"]],
    HoldComplete[Verbatim[Optional][_]] :> psqUnsup["OptionalWithoutDefault"],
    HoldComplete[Verbatim[Alternatives][qs__]] :> {"Alt", psqTrS[#, pol, mode, "Nested"] & /@ psqParts[HoldComplete[qs]]},
    HoldComplete[q_] :> {"Elem", psqTr[HoldComplete[q], pol, mode]}}];
psqSeqTest[q_HoldComplete, t_HoldComplete, pol_, mode_] := Module[{min, e0, nm, e},
   min = If[MatchQ[q, HoldComplete[Verbatim[BlankSequence][___]]], 1, 0];
   e0 = Replace[q, {HoldComplete[_[]] :> psqReg[{"Any"}], HoldComplete[_[h_Symbol]] :> psqReg[{"BlankH", HoldComplete[h]}],
      _ :> psqUnsup["UnsupportedPatternConstruct"]}];
   nm = psqCertName[t];
   e = Which[nm =!= None, psqReg[{"And", Union[{e0, psqReg[{"Pred", nm}]}]}], (mode === "P") === (pol === 1), e0, True, psqReg[{"None"}]];
   {"Rep", {"Elem", e}, min, Infinity}];
psqBranches[hp_HoldComplete] := Replace[hp, {
    HoldComplete[Verbatim[Alternatives][qs___]] :> Join @@ (psqBranches /@ psqParts[HoldComplete[qs]]),
    HoldComplete[(Verbatim[HoldPattern] | Verbatim[Except])[q_]] :> psqBranches[HoldComplete[q]],
    _ :> {hp}}];
psqCheckLinear[hp_HoldComplete] := Scan[psqCheckLinearBranch, psqBranches[hp]];
psqCheckLinearBranch[hp_HoldComplete] := Module[{h = hp /. Verbatim[Verbatim][_] -> Null, names, reps},
   names = Cases[h, Verbatim[Pattern][s_Symbol, _] :> HoldComplete[s], {0, Infinity}, Heads -> True];
   If[! DuplicateFreeQ[names], psqUnsup["RepeatedPatternNames"]];
   reps = Cases[h, (Verbatim[Repeated] | Verbatim[RepeatedNull])[r_, ___] :> HoldComplete[r], {0, Infinity}, Heads -> True];
   If[! FreeQ[reps, Verbatim[Pattern][_Symbol, _]], psqUnsup["PatternNameInsideRepeated"]]];
psqOpaqueList[hp_HoldComplete] := With[{h = hp /. Verbatim[Verbatim][_] -> Null}, Join[
    Cases[h, Verbatim[PatternTest][_, t_] /; psqCertName[HoldComplete[t]] === None :> HoldComplete[t], {0, Infinity}, Heads -> True],
    Cases[h, Verbatim[Condition][_, c_] :> HoldComplete[c], {0, Infinity}, Heads -> True]]];

(* ::Section:: *)
(* Finite automata over match sets *)

psqNFA[seq_] := Module[{n = 0, edges = {}, new, go, se},
   new[] := ++n;
   go[{"Elem", id_Integer}] := Module[{a = new[], b = new[]}, AppendTo[edges, {a, id, b}]; {a, b}];
   go[{"Seq", l_List}] := Module[{a = new[], cur, pr}, cur = a;
     Do[pr = go[x]; AppendTo[edges, {cur, 0, pr[[1]]}]; cur = pr[[2]], {x, l}]; {a, cur}];
   go[{"Alt", l_List}] := Module[{a = new[], b = new[], pr},
     Do[pr = go[x]; AppendTo[edges, {a, 0, pr[[1]]}]; AppendTo[edges, {pr[[2]], 0, b}], {x, l}]; {a, b}];
   go[{"Rep", x_, m_Integer, mx_}] := Module[{a = new[], cur, pr, b}, cur = a;
     Do[pr = go[x]; AppendTo[edges, {cur, 0, pr[[1]]}]; cur = pr[[2]], {m}];
     If[mx === Infinity,
      pr = go[x]; AppendTo[edges, {cur, 0, pr[[1]]}]; AppendTo[edges, {pr[[2]], 0, cur}]; {a, cur},
      b = new[]; AppendTo[edges, {cur, 0, b}];
      Do[pr = go[x]; AppendTo[edges, {cur, 0, pr[[1]]}]; cur = pr[[2]]; AppendTo[edges, {cur, 0, b}], {mx - m}]; {a, b}]];
   se = go[seq];
   <|"start" -> se[[1]], "final" -> se[[2]], "eps" -> GroupBy[Select[edges, #[[2]] === 0 &], First -> Last],
    "lab" -> GroupBy[Select[edges, #[[2]] =!= 0 &], First -> Rest]|>];
psqEClose[nfa_, set_List] := FixedPoint[Union[#, Flatten[Lookup[nfa["eps"], #, {}]]] &, Union[set]];
psqStepNFA[nfa_, set_List, m_List] := psqEClose[nfa,
   Flatten[Function[q, Cases[Lookup[nfa["lab"], q, {}], {l_, t_} /; MemberQ[m, l] :> t]] /@ set]];
psqInit[] := psqEClose[psqNFAs[#], {psqNFAs[#]["start"]}] & /@ psqNodeIds;
psqStep[c_List, m_List] := MapThread[psqStepNFA[psqNFAs[#1], #2, m] &, {psqNodeIds, c}];
psqAccepted[c_List] := Pick[psqNodeIds, MapThread[MemberQ[#2, psqNFAs[#1]["final"]] &, {psqNodeIds, c}]];
psqRunWord[ms_List] := Fold[psqStep, psqInit[], ms];

(* ::Section:: *)
(* Match sets *)

psqHeadKey[sh_] := Switch[sh["kind"], "Int", HoldComplete[Integer], "Str", HoldComplete[String],
   "Real", HoldComplete[Real], "Sym", HoldComplete[Symbol], "Rat", HoldComplete[Rational],
   "CpxE" | "CpxI", HoldComplete[Complex], "Comp", sh["headKey"]];
psqSat[i_, {"Any"}, _, _] := True;
psqSat[i_, {"None"}, _, _] := False;
psqSat[i_, {"BlankH", h_}, sh_, _] := psqHeadKey[sh] === h;
psqSat[i_, {"Lit", k_}, sh_, _] := sh["type"] === "leaf" && sh["key"] === k;
psqSat[i_, {"Node", hid_, _}, sh_, _] := sh["type"] === "node" && MemberQ[sh["headM"], hid] && MemberQ[sh["acc"], i];
psqSat[i_, {"Or", ids_}, _, v_] := AnyTrue[ids, v[[#]] &];
psqSat[i_, {"And", ids_}, _, v_] := AllTrue[ids, v[[#]] &];
psqSat[i_, {"Not", id_}, _, v_] := ! v[[id]];
psqSat[i_, {"Pred", nm_}, sh_, _] := MemberQ[psqCertified[nm], sh["kind"]];
psqMatchSet[sh_] := Module[{v = ConstantArray[False, Length[psqPats]]},
   Do[v[[i]] = TrueQ[psqSat[i, psqPats[[i]], sh, v]], {i, Length[psqPats]}];
   Flatten[Position[v, True]]];

(* ::Section:: *)
(* Representative atoms *)

psqLeafKind[HoldComplete[_Integer]] := "Int";
psqLeafKind[HoldComplete[_String]] := "Str";
psqLeafKind[HoldComplete[_Symbol]] := "Sym";
psqLeaves[w_HoldComplete] := Module[{keys, ints, strs, special},
   keys = Union[Cases[psqPats, {"Lit", k_} :> k], Cases[psqPats, {"BlankH", k_} :> k]];
   special = Union[psqSpecialKeys, {HoldComplete[Symbol]}];
   ints = Cases[keys, HoldComplete[i_Integer] :> i];
   strs = Cases[keys, HoldComplete[s_String] :> s];
   psqKInts = ints;
   psqOtherInt = NextPrime[Max[Append[Abs /@ ints, 2]] + 2];
   psqOtherStr = Replace[SelectFirst[CharacterRange["a", "z"], ! MemberQ[strs, #] &],
     _Missing :> "s" <> ToString[NestWhile[# + 1 &, 1, MemberQ[strs, "s" <> ToString[#]] &]]];
   Join[
    <|"type" -> "leaf", "kind" -> psqLeafKind[#], "key" -> #, "rep" -> #|> & /@ Complement[keys, special],
    {<|"type" -> "leaf", "kind" -> "Sym", "key" -> {"other", "Sym"}, "rep" -> w|>,
     <|"type" -> "leaf", "kind" -> "Int", "key" -> {"other", "Int"}, "rep" -> HoldComplete @@ {psqOtherInt}|>,
     <|"type" -> "leaf", "kind" -> "Str", "key" -> {"other", "Str"}, "rep" -> HoldComplete @@ {psqOtherStr}|>,
     <|"type" -> "leaf", "kind" -> "Real", "key" -> {"other", "Real"}, "rep" -> HoldComplete[0.5]|>},
    <|"type" -> "leaf", "kind" -> "Sym", "key" -> #, "rep" -> #|> & /@ special]];
psqRatRep[nk_, dk_] := Module[{big = NextPrime[Max[Append[Abs /@ psqKInts, 2]] + 2], n, d},
   Which[
    MatchQ[nk, HoldComplete[_Integer]] && MatchQ[dk, HoldComplete[_Integer]],
    n = First[nk]; d = First[dk]; If[d >= 2 && GCD[n, d] == 1, Rational[n, d], None],
    MatchQ[nk, HoldComplete[_Integer]], n = First[nk]; If[n == 0, None, Rational[n, NextPrime[Max[big, Abs[n]] + 1]]],
    MatchQ[dk, HoldComplete[_Integer]], d = First[dk]; If[d < 2, None, Rational[NextPrime[Max[big, d] + 1], d]],
    True, Rational[big, NextPrime[big + 1]]]];

(* ::Section:: *)
(* Saturation *)

psqSaturate[maxStates_] := Module[{states = {}, sig = <||>, configs, add, changed = True, doneHC = <||>, doneCfg = <||>,
    ratM, cpxM, intLeaves, parts, realLeaf},
   add[sh_, rep_, size_] := Module[{m = psqMatchSet[sh], s},
     s = If[sh["type"] === "leaf", {"leaf", sh["key"]}, {sh["kind"], m}];
     If[! KeyExistsQ[sig, s],
      If[Length[states] >= maxStates, Throw[$Failed, "PSQStateLimit"]];
      sig[s] = Length[states] + 1;
      AppendTo[states, <|"id" -> Length[states] + 1, "kind" -> sh["kind"],
        "key" -> If[sh["type"] === "leaf", sh["key"], None], "m" -> m, "rep" -> rep, "size" -> size,
        "headOK" -> psqCertifiedQ[Replace[rep, HoldComplete[h_] :> HoldComplete[h[]]]]|>];
      changed = True]];
   Do[add[l, l["rep"], 1], {l, psqLeafList}];
   ratM = psqLeafM[HoldComplete[Rational]]; cpxM = psqLeafM[HoldComplete[Complex]];
   intLeaves = Select[states, #["kind"] === "Int" &];
   Do[With[{r = psqRatRep[n["key"], d["key"]]},
      If[r =!= None, add[<|"type" -> "node", "kind" -> "Rat", "headM" -> ratM, "headKey" -> None,
         "acc" -> psqAccepted[psqRunWord[{n["m"], d["m"]}]]|>, HoldComplete @@ {r}, 3]]],
    {n, intLeaves}, {d, intLeaves}];
   parts = Select[states, MemberQ[{"Int", "Rat"}, #["kind"]] &];
   Do[If[im["key"] =!= HoldComplete[0],
      add[<|"type" -> "node", "kind" -> "CpxE", "headM" -> cpxM, "headKey" -> None,
        "acc" -> psqAccepted[psqRunWord[{re["m"], im["m"]}]]|>,
       HoldComplete @@ {Complex[ReleaseHold[re["rep"]], ReleaseHold[im["rep"]]]}, 1 + re["size"] + im["size"]]],
    {re, parts}, {im, parts}];
   realLeaf = SelectFirst[states, #["kind"] === "Real" &];
   add[<|"type" -> "node", "kind" -> "CpxI", "headM" -> cpxM, "headKey" -> None,
     "acc" -> psqAccepted[psqRunWord[{realLeaf["m"], realLeaf["m"]}]]|>, HoldComplete @@ {Complex[0.5, 0.5]}, 3];
   configs = <|psqInit[] -> {}|>;
   While[changed,
    changed = False;
    Do[If[! KeyExistsQ[doneCfg, {c, s["id"]}], doneCfg[{c, s["id"]}] = True;
       With[{c2 = psqStep[c, s["m"]]}, If[! KeyExistsQ[configs, c2], configs[c2] = Append[configs[c], s["id"]]; changed = True]]],
     {c, Keys[configs]}, {s, states}];
    Do[If[! MemberQ[psqSpecialKeys, h["key"]] && ! KeyExistsQ[doneHC, {h["id"], c}], doneHC[{h["id"], c}] = True;
       With[{word = configs[c]},
        add[<|"type" -> "node", "kind" -> "Comp", "headM" -> h["m"],
          "headKey" -> If[h["kind"] === "Sym" && MatchQ[h["key"], _HoldComplete], h["key"], None], "acc" -> psqAccepted[c]|>,
         Replace[Join @@ Prepend[states[[#, "rep"]] & /@ word, h["rep"]], HoldComplete[hh_, aa___] :> HoldComplete[hh[aa]]],
         1 + h["size"] + Total[states[[#, "size"]] & /@ word]]]],
     {h, Join[Select[states, #["headOK"] &], Select[states, ! #["headOK"] &]]}, {c, Keys[configs]}];
   ];
   states];

(* ::Section:: *)
(* Certification of counterexamples *)

SetAttributes[psqQuietQ, HoldAllComplete];
psqQuietQ[s_Symbol] := OwnValues[s] === {} && DownValues[s] === {} && UpValues[s] === {} && SubValues[s] === {} &&
   NValues[s] === {} && Complement[Attributes[s], {Temporary}] === {};
psqLeafWhitelist = HoldComplete /@ Unevaluated[{HoldComplete, True, False, Null, Pi, E, Symbol, Integer, Real, String, Rational, Complex, List}];
psqCertifiedQ[hc_HoldComplete] := Module[{heads, leaves},
   If[! FreeQ[hc, (_Integer | _Real | _String | _Rational | _Complex)[___]], Return[False, Module]];
   heads = Cases[hc, e : (h_Symbol)[___] /; ! AtomQ[Unevaluated[e]] :> HoldComplete[h], {1, Infinity}, Heads -> True];
   leaves = Cases[hc, s_Symbol :> HoldComplete[s], {1, Infinity}, Heads -> True];
   AllTrue[heads, # === HoldComplete[List] || (psqQuietQ @@ #) &] &&
    AllTrue[leaves, MemberQ[psqLeafWhitelist, #] || (psqQuietQ @@ #) &]];

(* ::Section:: *)
(* Decision *)

psqFreshSymbol[used___] := Module[{h},
   h = SelectFirst[ToExpression[$Context <> #, InputForm, HoldComplete] & /@ {"x", "y", "z", "u", "v", "w"},
     FreeQ[{used}, Replace[#, HoldComplete[s_] :> HoldPattern[s]]] && psqQuietQ @@ # &];
   If[MissingQ[h],
    h = ToExpression[$Context <> "x$" <> ToString[$ModuleNumber++], InputForm, HoldComplete];
    SetAttributes @@ Append[h, Temporary]];
   h];
psqRun[hA_HoldComplete, hB_HoldComplete, tc_] := (
   If[! (TrueQ[Positive[tc]] || tc === Infinity), Message[PatternSubsetQ::tcon, tc]; $Failed,
   Block[{psqPats = {}, psqIndex = <||>, psqNodeIds = {}, psqNFAs = <||>, psqIds = <||>, psqLeafList = {},
     psqLeafM = <||>, psqKInts = {}, psqOtherInt = 0, psqOtherStr = "", psqOpaque = {}},
    TimeConstrained[psqDecide[hA, hB, psqFreshSymbol[hA, hB]], tc,
     psqResult[Indeterminate, Missing["NotApplicable"], Missing["NotApplicable"], "ResourceLimit", Missing["NotApplicable"], Missing["NotAvailable"]]]]]);
psqResult[res_, method_, witness_, reason_, detail_, n_] := <|"Result" -> res, "Universe" -> "Canonical",
   "Method" -> method, "Witness" -> witness, "Reason" -> reason, "Detail" -> detail, "OpaqueParts" -> psqOpaque, "States" -> n|>;
psqModelError[st_, pairs_List] := Module[{bad},
   bad = SelectFirst[st, Function[s, psqCertifiedQ[s["rep"]] &&
       ! AllTrue[pairs, Replace[{s["rep"], #[[1]]}, {HoldComplete[e_], HoldComplete[p_]} :>
             Quiet[MatchQ[Unevaluated[e], HoldPattern[p]]]] === MemberQ[s["m"], #[[2]]] &]]];
   If[MissingQ[bad], None, bad["rep"]]];
psqDecide[hA_HoldComplete, hB_HoldComplete, w_HoldComplete] := Module[{c, st, ap, am, bp, bm, bad, cands, wit, chk, na = Missing["NotApplicable"]},
   If[! psqPredicatesIntact[], Return[psqResult[Indeterminate, na, na, "ModifiedPredicate", na, na], Module]];
   c = Catch[
     psqCheckLinear[hA]; psqCheckLinear[hB];
     psqIds = <|"A+" -> psqTr[hA, 1, "P"], "A-" -> psqTr[hA, 1, "M"], "B+" -> psqTr[hB, 1, "P"], "B-" -> psqTr[hB, 1, "M"]|>;
     psqNFAs = AssociationMap[psqNFA[psqPats[[#, 3]]] &, psqNodeIds];
     psqLeafList = psqLeaves[w];
     psqLeafM = Association[(#["key"] -> psqMatchSet[#]) & /@ psqLeafList];
     psqOpaque = Join[psqOpaqueList[hA], psqOpaqueList[hB]];
     True, "PSQUnsupported"];
   If[c =!= True, Return[psqResult[Indeterminate, na, na, "UnsupportedConstruct", c, na], Module]];
   st = Catch[psqSaturate[5000], "PSQStateLimit"];
   If[st === $Failed, Return[psqResult[Indeterminate, na, na, "ResourceLimit", na, na], Module]];
   {ap, am, bp, bm} = Lookup[psqIds, {"A+", "A-", "B+", "B-"}];
   If[psqOpaque === {},
    chk = psqModelError[st, {{hA, ap}, {hB, bp}}];
    If[chk =!= None, Return[psqResult[Indeterminate, na, na, "InternalCheckFailed", chk, Length[st]], Module]]];
   bad = Select[st, MemberQ[#["m"], ap] && ! MemberQ[#["m"], bm] &];
   If[bad === {}, Return[psqResult[True, If[psqOpaque === {}, "Automata", "Polarity"], na, na, na, Length[st]], Module]];
   cands = SortBy[Select[st, MemberQ[#["m"], am] && ! MemberQ[#["m"], bp] &], #["size"] &];
   If[cands === {}, Return[psqResult[Indeterminate, na, na, "OpaqueUndecided", na, Length[st]], Module]];
   wit = SelectFirst[cands, psqCertifiedQ[#["rep"]] &, Missing[]];
   If[MissingQ[wit], Return[psqResult[Indeterminate, na, na, "WitnessNotCertified", First[cands]["rep"], Length[st]], Module]];
   psqResult[False, If[psqOpaque === {}, "Automata", "Polarity"], wit["rep"], na, na, Length[st]]];

(* ::Section:: *)
(* Rule audit: dead rules, missing cases and overlaps, decided with PatternSubsetQ *)

PatternDisjointQ::prop = "`1` is not a known property; the only property is \"Certificate\".";
PatternDisjointQ::tcon = RuleAudit::tcon = PruneRules::tcon = RuleAuditPlot::tcon =
   "The value `1` of TimeConstraint should be a positive number or Infinity.";
RuleAudit::rules = PruneRules::rules = RuleAuditPlot::rules =
   "`1` should be a list of rules or a symbol with definitions.";
RuleAudit::attr = PruneRules::attr = RuleAuditPlot::attr =
   "Definitions of `1`, which has attributes `2`, are not supported.";
RuleAudit::dom = RuleAuditPlot::dom = "The domain `1` of a symbol should be a list with one pattern for each argument.";

Options[PatternDisjointQ] = {TimeConstraint -> 10};
Options[RuleAudit] = {TimeConstraint -> 10};
Options[PruneRules] = {TimeConstraint -> 10};
Options[RuleAuditPlot] = Join[{TimeConstraint -> 10}, Options[Graphics]];

raTimeQ[t_] := TrueQ[Positive[t]] || t === Infinity;
raNot[h_HoldComplete] := Replace[h, HoldComplete[q_] :> HoldComplete[Except[q]]];

PatternDisjointQ[pA_, pB_, opts : OptionsPattern[]] := With[{r = raDisjoint[HoldComplete[pA], HoldComplete[pB], OptionValue[TimeConstraint]]},
   r["Result"] /; AssociationQ[r]];
PatternDisjointQ[pA_, pB_, "Certificate", opts : OptionsPattern[]] := With[{r = raDisjoint[HoldComplete[pA], HoldComplete[pB], OptionValue[TimeConstraint]]},
   r /; AssociationQ[r]];
PatternDisjointQ[pA_, pB_, prop : Except["Certificate" | _Rule | _RuleDelayed], OptionsPattern[]] :=
  Null /; (Message[PatternDisjointQ::prop, prop]; False);
PatternDisjointQ[args___] := Null /; (CheckArguments[PatternDisjointQ[args], {2, 3}]; False);
raDisjoint[hA_, hB_, tc_] := If[raTimeQ[tc], psqRun[hA, raNot[hB], tc], Message[PatternDisjointQ::tcon, tc]; $Failed];

(* held left-hand sides; a condition in the right-hand side can reject the rule, so it is made part of the pattern *)
raGuard[h_HoldComplete, rhs_HoldComplete] := If[FreeQ[rhs, Condition], h,
   Replace[h, HoldComplete[p_] :> HoldComplete[Condition[p, raOpaque]]]];
raHead[h_HoldComplete, f_Symbol, HoldComplete[g_]] := Replace[h, {
    HoldComplete[Verbatim[HoldPattern][f[args___]]] :> HoldComplete[HoldPattern[g[args]]],
    HoldComplete[Verbatim[HoldPattern][Verbatim[Condition][f[args___], c_]]] :> HoldComplete[HoldPattern[Condition[g[args], c]]]}];
raUnhead[f_Symbol, HoldComplete[g_], used_][x_] := With[{new = psqFreshSymbol[used, x]},
   Replace[new, HoldComplete[s_] :> (Replace[x, HoldPattern[g][a___] :> f[a], {0, Infinity}, Heads -> True] /. HoldPattern[g] :> s)]];

raPrepare[head_, rules : {(_Rule | _RuleDelayed) ...}, domain_] := <|
   "Shown" -> Table[Extract[rules, {i, 1}, HoldForm], {i, Length[rules]}], "Back" -> Identity,
   "Patterns" -> Table[raGuard[Extract[rules, {i, 1}, HoldComplete], Extract[rules, {i, 2}, HoldComplete]], {i, Length[rules]}],
   "Domain" -> Replace[domain, HoldComplete[None] -> None]|>;
raPrepare[head_, f_Symbol, domain_] := Module[{dv = DownValues[f], bad = Intersection[Attributes[f], {Flat, Orderless, OneIdentity}], g, dom},
   If[dv === {}, Message[head::rules, HoldForm[f]]; Return[$Failed, Module]];
   If[bad =!= {}, Message[head::attr, HoldForm[f], bad]; Return[$Failed, Module]];
   If[! MatchQ[domain, HoldComplete[None] | HoldComplete[_List]], Message[head::dom, First[domain]]; Return[$Failed, Module]];
   g = ToExpression[$Context <> "f$" <> ToString[$ModuleNumber++], InputForm, HoldComplete];
   SetAttributes @@ Append[g, Temporary];
   dom = Replace[{domain, g}, {{HoldComplete[None], _} -> None, {HoldComplete[{a___}], HoldComplete[g1_]} :> HoldComplete[g1[a]]}];
   <|"Shown" -> Table[Replace[Extract[dv, {i, 1}, HoldForm], HoldForm[Verbatim[HoldPattern][p_]] :> HoldForm[p]], {i, Length[dv]}],
    "Back" -> raUnhead[f, g, {dv, domain}],
    "Patterns" -> Table[raGuard[raHead[Extract[dv, {i, 1}, HoldComplete], f, g], Extract[dv, {i, 2}, HoldComplete]], {i, Length[dv]}],
    "Domain" -> dom|>];
raPrepare[head_, x_, _] := (Message[head::rules, HoldForm[x]]; $Failed);

raUnion[l_List] := Replace[Join @@ Prepend[l, HoldComplete[]], HoldComplete[a___] :> HoldComplete[Alternatives[a]]];
raSupport[h_HoldComplete] := Block[{psqPats = {}, psqIndex = <||>, psqNodeIds = {}, psqOpaque = {}},
   Catch[psqCheckLinear[h]; psqTr[h, 1, "P"]; psqTr[h, 1, "M"]; True, "PSQUnsupported"]];
raRejects[HoldComplete[e_], h_HoldComplete] := psqOpaqueList[h] === {} && FreeQ[h, raOpaque] &&
   Replace[h, HoldComplete[p_] :> ! Quiet[MatchQ[Unevaluated[e], HoldPattern[p]]]];

(* a certificate for "h is included in the union of the patterns idx"; unsupported patterns are left out of the
   union, which keeps True valid, and False is accepted only if the witness is rejected by each of them *)
raInclusion[h_, pats_, idx_, sup_, tc_] := Module[{ok = Select[idx, sup[[#]] === True &], out, r},
   out = Complement[idx, ok];
   r = psqRun[h, raUnion[pats[[ok]]], tc];
   If[r["Result"] === False && ! AllTrue[out, raRejects[r["Witness"], pats[[#]]] &],
    r = Join[r, <|"Result" -> Indeterminate, "Reason" -> "UnsupportedEarlierRule", "Detail" -> out, "Witness" -> Missing["NotApplicable"]|>]];
   r];
raCover[h_, pats_, idx_, sup_, tc_] := Fold[
   If[psqRun[h, raUnion[pats[[DeleteCases[#1, #2]]]], tc]["Result"] === True, DeleteCases[#1, #2], #1] &,
   Select[idx, sup[[#]] === True &], Reverse[Select[idx, sup[[#]] === True &]]];

raReason[r_] := Replace[{r["Reason"], r["Detail"]}, {{"UnsupportedConstruct", d_} :> d, {x_, _} :> x}];
raAudit[prep_Association, tc_, pairsQ_] := Module[{pats = prep["Patterns"], back = prep["Back"], n, sup, na = Missing["NotApplicable"], rules, ex, pairs, over},
   n = Length[pats]; sup = raSupport /@ pats;
   rules = Table[
     With[{r = If[sup[[i]] === True, raInclusion[pats[[i]], pats, Range[i - 1], sup, tc], <|"Result" -> Indeterminate, "Reason" -> sup[[i]], "Detail" -> None|>]},
      <|"Index" -> i, "Pattern" -> prep["Shown"][[i]],
       "Status" -> Replace[r["Result"], {True -> "Unreachable", False -> "Reachable", _ -> "Undecided"}],
       "CoveredBy" -> If[r["Result"] === True, raCover[pats[[i]], pats, Range[i - 1], sup, tc], na],
       "Witness" -> If[r["Result"] === False, back[r["Witness"]], na],
       "Reason" -> If[r["Result"] === Indeterminate, raReason[r], na]|>], {i, n}];
   ex = If[prep["Domain"] === None, <|"Result" -> na, "Witness" -> na|>, raInclusion[prep["Domain"], pats, Range[n], sup, tc]];
   over = If[pairsQ, Table[{p, If[AllTrue[p, sup[[#]] === True &], psqRun[pats[[p[[1]]]], raNot[pats[[p[[2]]]]], tc], <|"Result" -> Indeterminate|>]}, {p, Subsets[Range[n], {2}]}], {}];
   <|"Rules" -> rules, "Unreachable" -> Cases[rules, KeyValuePattern[{"Index" -> i_, "Status" -> "Unreachable"}] :> i],
    "Undecided" -> Cases[rules, KeyValuePattern[{"Index" -> i_, "Status" -> "Undecided"}] :> i],
    "Exhaustive" -> ex["Result"], "Uncovered" -> If[ex["Result"] === False, back[ex["Witness"]], na],
    "Overlaps" -> Cases[over, {p_, r_} /; r["Result"] === False :> <|"Rules" -> p, "Witness" -> back[r["Witness"]]|>],
    "UndecidedPairs" -> Cases[over, {p_, r_} /; r["Result"] === Indeterminate :> p],
    "OrderIndependent" -> Which[AnyTrue[over, #[[2]]["Result"] === False &], False, AllTrue[over, #[[2]]["Result"] === True &], True, True, Indeterminate]|>];

raRun[head_, rules_, domain_, tc_, pairsQ_] := Module[{prep},
   If[! raTimeQ[tc], Message[head::tcon, tc]; Return[$Failed, Module]];
   prep = raPrepare[head, rules, domain];
   If[prep === $Failed, $Failed, raAudit[prep, tc, pairsQ]]];

RuleAudit[rules_, opts : OptionsPattern[]] := With[{r = raRun[RuleAudit, rules, HoldComplete[None], OptionValue[TimeConstraint], True]}, r /; r =!= $Failed];
RuleAudit[rules_, domain : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
  With[{r = raRun[RuleAudit, rules, HoldComplete[domain], OptionValue[TimeConstraint], True]}, r /; r =!= $Failed];
RuleAudit[args___] := Null /; (CheckArguments[RuleAudit[args], {1, 2}]; False);

PruneRules[rules_, opts : OptionsPattern[]] := With[{r = raRun[PruneRules, rules, HoldComplete[None], OptionValue[TimeConstraint], False]},
   Delete[If[ListQ[rules], rules, DownValues[rules]], List /@ r["Unreachable"]] /; r =!= $Failed];
PruneRules[args___] := Null /; (CheckArguments[PruneRules[args], 1]; False);

(* ::Section:: *)
(* Plot *)

raColor = <|"Reachable" -> RGBColor[0.14, 0.30, 0.50], "Unreachable" -> RGBColor[0.80, 0.24, 0.16], "Undecided" -> RGBColor[0.87, 0.61, 0.11]|>;
raArc[i_, j_, w_] := BezierCurve[{{-0.22, -i}, {-w Abs[i - j]^0.7, -i}, {-w Abs[i - j]^0.7, -j}, {-0.22, -j}}];
raHeld[HoldComplete[e_]] := HoldForm[e];
raShow[x_] := StringReplace[ToString[x, InputForm], StartOfString ~~ "HoldForm[" ~~ t__ ~~ "]" ~~ EndOfString :> t];
raGraphics[a_Association, gopts___] := Module[{rows = a["Rules"], n, last, note, left, right, pt = 48},
   n = Length[rows];
   note[r_] := Switch[r["Status"], "Unreachable", If[r["CoveredBy"] === {}, "matches nothing", "covered by " <> StringRiffle[r["CoveredBy"], ", "]],
     "Reachable", "e.g. " <> raShow[raHeld[r["Witness"]]], _, "undecided: " <> ToString[r["Reason"]]];
   last = Switch[a["Exhaustive"],
     True, {raColor["Reachable"], Text[Style["every case of the domain is covered", 12, Bold], {0.4, -n - 1}, {-1, 0}]},
     False, {raColor["Unreachable"], Circle[{0, -n - 1}, 0.2], Text[Style["not covered: " <> raShow[raHeld[a["Uncovered"]]], 12, Bold], {0.4, -n - 1}, {-1, 0}]},
     Indeterminate, {raColor["Undecided"], Text[Style["coverage of the domain undecided", 12, Bold], {0.4, -n - 1}, {-1, 0}]}, _, {}];
   left = 0.45 + 0.55 Max[0, Sequence @@ (Abs[Subtract @@ #]^0.7 & /@ Join[#["Rules"] & /@ a["Overlaps"],
           Flatten[Table[{r["Index"], j}, {r, Select[rows, #["Status"] === "Unreachable" &]}, {j, r["CoveredBy"]}], 1]])];
   right = 0.6 + Max[4, Sequence @@ (((8.1 StringLength[raShow[#["Pattern"]]] + 6.1 StringLength[note[#]] + 24)/pt) & /@ rows),
       If[a["Exhaustive"] === False, (7.2 StringLength[raShow[raHeld[a["Uncovered"]]]] + 90)/pt, 0]];
   Graphics[{
     {GrayLevel[0.72], AbsoluteThickness[1], raArc[Sequence @@ #["Rules"], 0.55] & /@ a["Overlaps"]},
     {raColor["Unreachable"], AbsoluteThickness[2], Arrowheads[{{0.022, 0.93}}],
      Table[Arrow[raArc[r["Index"], j, 0.55]], {r, Select[rows, #["Status"] === "Unreachable" &]}, {j, r["CoveredBy"]}]},
     Table[{raColor[r["Status"]], Disk[{0, -r["Index"]}, 0.2], Text[Style[r["Index"], 11, Bold, White], {0, -r["Index"]}],
       Text[Row[{Style[raShow[r["Pattern"]], 13, FontFamily -> "Source Code Pro", If[r["Status"] === "Unreachable", GrayLevel[0.55], GrayLevel[0.1]]],
          Spacer[14], Style[note[r], 11, Italic, raColor[r["Status"]]]}], {0.4, -r["Index"]}, {-1, 0}]}, {r, rows}],
     last}, gopts, AspectRatio -> Automatic, ImageSize -> Round[pt*(left + right)], PlotRangePadding -> {{0, 0}, {0.35, 0.35}},
    PlotRange -> {{-left, right}, {-n - If[last === {}, 0, 1], -1}}]];
RuleAuditPlot[a_Association?(KeyExistsQ[#, "Rules"] &), opts : OptionsPattern[]] := raGraphics[a, Sequence @@ FilterRules[{opts}, Options[Graphics]]];
RuleAuditPlot[rules_, opts : OptionsPattern[]] := With[{r = raRun[RuleAuditPlot, rules, HoldComplete[None], OptionValue[TimeConstraint], True]},
   raGraphics[r, Sequence @@ FilterRules[{opts}, Options[Graphics]]] /; r =!= $Failed];
RuleAuditPlot[rules_, domain : Except[_Rule | _RuleDelayed], opts : OptionsPattern[]] :=
  With[{r = raRun[RuleAuditPlot, rules, HoldComplete[domain], OptionValue[TimeConstraint], True]},
   raGraphics[r, Sequence @@ FilterRules[{opts}, Options[Graphics]]] /; r =!= $Failed];
RuleAuditPlot[args___] := Null /; (CheckArguments[RuleAuditPlot[args], {1, 2}]; False);

Protect[PatternSubsetQ, PatternDisjointQ, RuleAudit, PruneRules, RuleAuditPlot];

End[];

EndPackage[];
