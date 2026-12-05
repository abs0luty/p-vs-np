# 52 — The December 2026 "P = BQP" rumour: a dossier

**Verdict: no proof exists.** The claim traces to Martin Shkreli's Godel Terminal, is denied by OpenAI
scientists, and has no paper, preprint, or formalisation. It should be treated as a market rumour, not
a mathematical result.

## Timeline (US dates)

* Nov 25: Aaronson (Shtetl-Optimized) says he is "virtually certain" the AI labs are sitting on
  bombshells but "much less confident about the specific nature"; later asks people to stop citing him
  as claiming the labs have factoring in P.
* Nov 26: a rumour of a P=BQP proof at a closed-door MIT workshop circulates; Google's Tarun Kathuria
  calls it "incredibly distorted".
* Nov 30: Anthropic publishes lattice-crypto papers (Ring/Module-LWE) — theoretical, no practical break.
* Dec 2: NSA/CISA/ONCD advisory urges post-quantum migration, citing recent discoveries; joint
  statement: no "immediate, widespread threat".
* Dec 3: FT (corroborated by NYT) reports OpenAI and Anthropic privately briefed US officials; the
  findings do not break RSA-2048 and differ from Anthropic's papers. No mention of P=BQP.
* Dec 4: Shkreli posts "OPENAI DISCLOSES P=BQP TO INTELLIGENCE COMMUNITY", calling the algorithm
  "PRESENTLY GALACTIC", and separately claims a practical P-256 break — internally inconsistent.
* Dec 5: denials: OpenAI scientist Dan Roberts ("we do not have this result"), Will Depue (sources
  inside OpenAI "directly from senior people"), UK NCSC ("no immediate danger"). Bitcoin fell ~30%
  over two days amid the rumours.

## Artifacts

None. arXiv API queries for "P = BQP" (Nov–Dec 2026), ECCC BQP pages, and GitHub/Lean 4 searches
return nothing. The Lean-formalised result in circulation is the Aaronson–Ambainis conjecture, a
different statement.

## Plausibility and barriers

`P = BQP` would give `BPP = P`, factoring and discrete log in P (Shor), and no superpolynomial quantum
speedup for decision problems; it would not imply `P = NP`. It is not known false — `BQP ⊆ PP ⊆ PSPACE`
and P vs PP is open — but is overwhelmingly expected to be false. Any proof must be non-relativising:
Bernstein–Vazirani (1993) and Simon (1994) give oracles `A` with `BQP^A ⊄ BPP^A`, and Aaronson (2010,
arXiv:0910.4698) gives `BQP^A ⊄ PH^A`. Conversely, Fortnow–Rogers (*JCSS* 59(2), 1999; arXiv
cs/9811023) construct a relativised world where `P = BQP` **and the polynomial hierarchy is infinite**,
so relativisation alone neither proves nor refutes the statement — the obstruction is specific oracles,
not relativisation in general. "Galactic" (polynomial with astronomical constants) is a real category:
it would collapse the classes with no cryptographic bite, which makes Shkreli's simultaneous "galactic
algorithm" and "practical break" claims inconsistent. Finally, P vs BQP concerns decision problems;
sampling tasks (BosonSampling, random-circuit sampling, IQP) are not automatically affected.

## What a credible claim would need

A public paper with named authors and a precise theorem; definition-fidelity checks (uniform vs
non-uniform, decision vs promise vs sampling, error bounds, explicit constants); independent review
addressing the oracle barriers; and, by this repository's standard, a machine-checkable artifact.

**Source-quality note.** The FT and X posts were not directly fetchable during this check; quote wording
comes from multiple independent aggregators and should be treated as reported-not-primary.

## Sources

* Shtetl-Optimized: <https://scottaaronson.blog/?category_name=complexity>
* Nature news: <https://www.nature.com/articles/d41586-026-03875-6>
* The Verge: <https://www.theverge.com/ai-artificial-intelligence/1047388/a-mystery-cybersecurity-paper-is-sowing-panic-in-the-ai-world>
* heise: <https://www.heise.de/en/news/NSA-asked-OpenAI-and-Anthropic-to-pause-AI-cryptography-research-11548799.html>
* OfficeChai (Shkreli claims): <https://officechai.com/ai/martin-shkreli-claims-openai-has-disclosed-a-pbqp-result-to-us-intelligence-says-p-256-curve-has-a-practical-break/>
* BlockBeats denial: <https://en.theblockbeats.news/flash/381131>
* Interesting Engineering: <https://interestingengineering.com/ai-robotics/openai-p-bqp-unverified-claim-bitcoin-quantum-security>
* Fortnow–Rogers: <https://arxiv.org/abs/cs/9811023>
* Aaronson, BQP vs PH: <https://arxiv.org/abs/0910.4698>
* Complexity Zoo, BQP: <https://complexityzoo.net/Complexity_Zoo:B#bqp>
