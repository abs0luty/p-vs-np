"""
Check 2: the polynomial-hierarchy collapse.

The task asks for the exact statement (Karp–Lipton) and its hypothesis. A
collapse is a structural theorem, not a finite statement, so it has no
small-scale refutation test; what CAN be run is an exhaustive check that the
*implication web itself* is consistent and that, under the cited edges,
'P = NP' forces each listed consequence in every logically admissible world.

Two theorems, stated precisely (do not conflate them):

  (T1, direct)   If P = NP, then PH = P.
      Proof: P=NP gives Sigma_1 = P. By induction, if Sigma_k = P then
      Sigma_{k+1} = NP^{Sigma_k} = NP^{P} = NP = P; dually Pi_k = P.
      So every level of PH equals P, i.e. PH = P.  [Stockmeyer 1976]

  (T2, KARP–LIPTON 1980)  If NP ⊆ P/poly, then PH = Sigma_2^P.
      I.e. the polynomial hierarchy collapses to its SECOND level
      (Sigma_2^P = Pi_2^P = PH). Hypothesis: NP has polynomial-size circuits.

  Note: P=NP is stronger than NP ⊆ P/poly (since P ⊆ P/poly); T1's collapse
  (PH = P) is strictly stronger than T2's (PH = Sigma_2). T2 is the
  *nonuniform* analogue and does NOT follow from T1.

This file: (1) prints those statements; (2) exhaustively enumerates the
1024 truth-assignments of the atomic claims and keeps the ones consistent
with every implication edge / definitional equivalence, then reports what is
forced in every world where P=NP holds. This checks the *logic of the web*
(each edge is a cited theorem), not the mathematics of any single edge.

Run:  python3 -I collapse_check.py
"""
import itertools

ATOMS = ["P=NP", "SATinP", "NP=coNP", "PH=P", "NP_subset_Ppoly",
         "PH=S2", "FACTinP", "GIinP", "ETH", "OWFexists"]

# edge(a, b) means: in every admissible world, a -> b.
# We encode: definitional equivalence, cited implications, and the two collapses.
def admissible(w):
    PNP, SATP, NCO, PHP, NPP, PHS2, FAC, GI, ETH, OWF = w
    return all([
        PNP == SATP,          # Cook-Levin 1971/1973: P=NP  <=>  SAT in P
        (not PNP) or NPP,     # P=NP -> NP subset P/poly   (P subset P/poly)
        (not PNP) or NCO,     # P=NP -> NP=coNP            (P closed under complement)
        (not PNP) or PHP,     # P=NP -> PH=P               (T1, Stockmeyer 1976)
        (not PNP) or FAC,     # P=NP -> FACT in P          (FACT in NP; Cook-Levin)
        (not PNP) or GI,      # P=NP -> GI in P            (GI in NP)
        (not PNP) or (not ETH),   # P=NP -> not ETH        (Impagliazzo-Paturi 2001)
        (not PNP) or (not OWF),   # P=NP -> no one-way functions
        (not PHP) or PHS2,    # PH=P -> PH=Sigma_2
        (not NPP) or PHS2,    # Karp-Lipton 1980: NP subset P/poly -> PH=Sigma_2
    ])

def main():
    print("(T1) P=NP  =>  PH = P                                   [Stockmeyer 1976]")
    print("(T2) NP subset P/poly  =>  PH = Sigma_2^P  (KL 1980; hypothesis = NP has poly-size circuits)")

    worlds = list(itertools.product([False, True], repeat=len(ATOMS)))
    good = [w for w in worlds if admissible(w)]
    pnp_worlds = [w for w in good if w[0]]      # P=NP true
    print("\nAtomic claims:", ", ".join(ATOMS))
    print("admissible worlds: %d / %d" % (len(good), len(worlds)))
    print("admissible worlds with P=NP: %d (web is consistent with the conditional)" % len(pnp_worlds))

    forced = ["NP=coNP", "PH=P", "NP_subset_Ppoly", "PH=S2", "FACTinP", "GIinP"]
    forced_idx = [ATOMS.index(a) for a in forced]
    print("\nIn EVERY admissible P=NP world, the following are forced true:")
    allforced = True
    for a, i in zip(forced, forced_idx):
        vals = {w[i] for w in pnp_worlds}
        ok = (vals == {True})
        allforced &= ok
        print("  %-16s values=%s  forced=%s" % (a, vals, ok))
    # ETH must be forced false; OWF existence forced false
    for a, i in [("ETH", ATOMS.index("ETH")), ("OWFexists", ATOMS.index("OWFexists"))]:
        vals = {w[i] for w in pnp_worlds}
        ok = (vals == {False})
        allforced &= ok
        print("  %-16s values=%s  forced-false=%s" % (a, vals, ok))
    print("\nimplication web logic consistent and complete:", allforced)

if __name__ == "__main__":
    main()
