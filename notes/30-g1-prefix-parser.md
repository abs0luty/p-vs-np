# 30 — `G1` is a prefix parser, not a whole-block validator

A correction to the task brief I gave the G1 agent, proved against `parseC` itself. The G1 machine was
being specified to reject trailing bits, runaway `inp` indices, and non-empty final stacks. None of
that describes `G1`: `G1` is the `isSome` of `parseC`, and `parseC` is permissive.

## The exact semantics

```
decInst_always_some : ∀ bs, ∃ p, decInst bs = some p
G1_eq              : G1 x w depends only on w
G1_eq_parseC       : G1 x w = (parseC ((takeUnary w).1 + 1) (takeUnary w).2).isSome
```

`decInst` is total, so `G1`'s `none` arm is unreachable and `G1` does not depend on the instance at
all — only on the witness header and the circuit block. Two concrete proved counterexamples to the
brief:

```
G1_accepts_trailing  : G1 [] (encNat 1 ++ (encC (inp 0) ++ [true,true,true])) = true
G1_accepts_runaway_inp : G1 [] (encNat 1 ++ [false,true,true]) = true
```

`parseC _ (false :: rest)` always succeeds (the `inp` branch reads its index off the running unary
string), so a block ending in `false` followed by an unterminated run is accepted. And `parseC` returns
the first complete term with the rest as remainder, so trailing bits are ignored. The only prose
requirement that does hold is the unterminated header → empty block → `parseC _ [] = none`.

This is consistent with `gate_decomp`: the decomposition uses exactly these permissive leaves, and
`G1_honest_witness` shows every `localWitness` shape is accepted.

## The fuel is a depth bound

The numeral `L` in the witness is a *recursion-depth* budget, nothing else:

```
RawParse_depth_le        : fuel ≥ depth of the parsed term
RawParse_depth_le_length : depth ≤ block length
parseC_large             : any successful parse survives fuel |bs| + 1
depthOf_le_encC_len
parseC_enc_len_fuel      : parseC ((encC C).length+1) (encC C ++ rest) = some (C, rest)
```

So a `G1` machine must (a) parse a prefix, accepting at the first complete term, (b) track depth and
reject when a gate would recurse past `L+1`, (c) ignore trailing bits, and (d) allow a runaway `inp`
index inside the fuel budget. That is the opposite accept/reject shape from `scanTagM`.

## What the machine-level core still gives us

`GateG1Scan.lean` proves the arbitrary-bit strict-validator core anyway, because it is reusable:

```
peel_spec               : a decoded token reconstructs the bit string
tokenize_spec           : a successful tokenisation reconstructs bs = encToks ts
scanTagM_tokenize_verdict : whole-input tokenisation gives the runToks verdict at the horizon
```

plus truncation rejection (`[true]`, `[true,true]`) and the underflow path. It validates the strict
predicate, not `G1`; the note's point is that a `G1` machine cannot be built on this route unchanged.

## Consequence

`G1CleanTarget` was not reached. The remaining engineering is now precisely stated: a prefix parser
with a depth counter primed to `L+1`, permissive trailing/runaway behaviour, header handling, and the
rewind/erase cleanup. Main build after merging both files: 116 jobs; no `sorryAx`.
