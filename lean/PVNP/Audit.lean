/-
Axiom audit. Every theorem below must report no `sorryAx`.

`Classical.em` shows up in `exists_separator_of_ne` only because that statement
is nonconstructive (it is a classical case split), not because anything is
assumed about P or NP.

Run with `lake build`, or `lake env lean PVNP/Audit.lean` for the output.
-/

import PVNP

#print axioms PVNP.Model.memP_subset_memNP
#print axioms PVNP.Model.memP_of_reduces
#print axioms PVNP.Model.memNP_of_reduces
#print axioms PVNP.Model.reduces_refl
#print axioms PVNP.Model.reduces_trans
#print axioms PVNP.Model.memNP_subset_memP_of_hard_in_P
#print axioms PVNP.Model.eq_of_complete_in_P
#print axioms PVNP.Model.exists_separator_of_ne
#print axioms PVNP.Model.memP_congr
#print axioms PVNP.Model.memP_compl
#print axioms PVNP.Model.memP_inter
#print axioms PVNP.Model.memP_union
#print axioms PVNP.Model.np_eq_conp_of_P_eq_NP
#print axioms PVNP.Model.ne_of_conp_ne
#print axioms PVNP.Model.ne_of_np_not_subset
#print axioms PVNP.Model.subset_of_P_eq_NP

-- Ladner padding fragment (Option A): self-delimiting encoding, the reduction
-- `SAT ≤p padded SAT`, and hardness transfer.
#print axioms PVNP.allTrue_ones
#print axioms PVNP.ones_length
#print axioms PVNP.dbl_length
#print axioms PVNP.encode_length
#print axioms PVNP.encode_cons
#print axioms PVNP.parseAux_pad
#print axioms PVNP.pad_injective
#print axioms PVNP.padded_pad_iff
#print axioms PVNP.pad_length
#print axioms PVNP.pad_length_bound
#print axioms PVNP.reduces_to_padded
#print axioms PVNP.padded_in_P_imp_original_in_P
#print axioms PVNP.sat_in_P_of_padded_in_P
#print axioms PVNP.padded_not_in_P
#print axioms PVNP.padded_npHard

-- Explicit machine model: P, NP, and the unconditional containment.
-- This is the first place in the repo where P and NP are *defined* rather than
-- left primitive; `P_subset_NP` is the basic lemma that follows.
#print axioms PVNP.P_subset_NP
#print axioms PVNP.evenLen_inP

-- The absorption repair: an absorbing machine's verdict cannot change after it
-- halts, so the existential halting time in `PolyTimeK` is well defined.
#print axioms PVNP.Absorbing.run_halt_state
#print axioms PVNP.Absorbing.accept_stable
#print axioms PVNP.evenLen_inNP

-- Cook–Levin, reachable half: witness assignment encoding, the circuit→CNF
-- composition, and the polynomial clause bound. The machine→circuit step
-- (tableau / P ⊆ P/poly) is isolated in the `CircVerifier` hypothesis; it is
-- NOT derived from `Complexity.Machine` here.
#print axioms PVNP.witness_sat_iff
#print axioms PVNP.CircVerifier.sat_iff
#print axioms PVNP.CircVerifier.cnf_length_poly
#print axioms PVNP.reduces_to_sat_of_circuit_verifier
#print axioms PVNP.sat_iff_of_machine_to_circuit
#print axioms PVNP.inNP_to_sat_of_machine_to_circuit

-- DPLL: correctness and the node-count bound. The bound is an UPPER bound of
-- 2^(k+1)-1; it does not by itself show the algorithm is not polynomial.
#print axioms DPLL.sat_restrict
#print axioms DPLL.Sat_split
#print axioms DPLL.solve_correct
#print axioms DPLL.solve_nodes_bound
#print axioms DPLL.solve_nodes_le
#print axioms DPLL.exponential_worst_case_bound

-- abelian squares (correction to arXiv:2604.23188)
#print axioms PVNP.countA_append
#print axioms PVNP.not_isAbelianSquare_of_countA_one
#print axioms PVNP.countA_bab
#print axioms PVNP.isAbelianSquare_factor_of_bab_is_all_b

-- Williamson array: symmetry + pairwise commutativity + AAᵀ+BBᵀ+CCᵀ+DDᵀ = 4m·I
-- give a Hadamard matrix of order 4m. Circulant structure is not used.
#print axioms Williamson.mul_tr_eq_of_symm_comm
#print axioms Williamson.block_hadamard
#print axioms Williamson.Hblk_isUnit
#print axioms Williamson.williamson_hadamard

-- Legendre pairs: autocorrelation, the sum identity, and the +/-1 consequence
#print axioms PVNP.Legendre.autocorrNat_sum
#print axioms PVNP.Legendre.autocorrNat_zero
#print axioms PVNP.Legendre.sum_sq_of_legendre
#print axioms PVNP.Legendre.seqSum_sq_eq_one
#print axioms PVNP.Legendre.seqSum_eq_one_or_neg_one

-- Bordered two-circulant array: entries are ±1 and border row 0 is orthogonal
-- to every row (under Σa = Σb = 1).
#print axioms PVNP.Legendre.entry_pmOne
#print axioms PVNP.Legendre.row_zero_self
#print axioms PVNP.Legendre.row_zero_row_one
#print axioms PVNP.Legendre.row_zero_orthogonal

-- Cooper-Wallis: the Williamson array is Hadamard given symmetry, pairwise
-- commutativity and AA^T+BB^T+CC^T+DD^T = 4t*I. Circulant structure is not assumed.
#print axioms PVNP.CooperWallis.tr_rev
#print axioms PVNP.CooperWallis.rev_isSelfInverse
#print axioms PVNP.CooperWallis.williamson_hadamard

-- Polynomial hierarchy: coNP, the Sigma/Pi levels, and the collapse.
-- `P ⊆ Sigma k` is unconditional; `Sigma k ⊆ P` from `P = NP` is unconditional
-- at k = 1 and uses `PairBridge` (input pairing on two tapes) for general k.
#print axioms PVNP.InP_compl
#print axioms PVNP.InP_not_not
#print axioms PVNP.InNP_iff_Sigma_one
#print axioms PVNP.InCoNP_iff_Pi_one
#print axioms PVNP.InP_subset_Sigma
#print axioms PVNP.InP_subset_Pi
#print axioms PVNP.p_eq_np_collapses_one
#print axioms PVNP.p_eq_np_collapses_pi_one
#print axioms PVNP.p_eq_np_collapses
#print axioms PVNP.p_eq_np_collapses_pi

-- Karp–Lipton fragment (PVNP/KarpLipton.lean): P/poly in circuit and advice
-- form, the Σ₂/Π₂ vocabulary, the reduction under NP ⊆ P/poly, the isolated
-- verification step, and the fixed-horizon normal form `PolyTimeHorizon`.
#print axioms PVNP.PFormula_compl
#print axioms PVNP.PFormula_and
#print axioms PVNP.PFormula_or
#print axioms PVNP.PFormula_firstBit
#print axioms PVNP.PFormula_allBits
#print axioms PVNP.InP_subset_PAdvice
#print axioms PVNP.PAdvice_compl
#print axioms PVNP.NP_subset_PFormula_coNP
#print axioms PVNP.InCoNP_subset_Sigma2
#print axioms PVNP.pi2_universal_of_circuits
#print axioms PVNP.karp_lipton_of_verification
#print axioms PVNP.InP_subset_Sigma2
#print axioms PVNP.InPHorizon.subset_InP

-- The degenerate model, recorded (PVNP/Degeneracy.lean).  `PolyTimeWeakK` is
-- the old `PolyTimeK`, without the `Absorbing` hypothesis.  Under it every
-- Boolean function is polynomial time (`PolyTimeWeak_all`), hence P and NP are
-- all languages (`InPWeak_all`, `InNPWeak_all`), and the Karp–Lipton
-- hypothesis `NP ⊆ P/poly` says only that every language has polynomial-size
-- circuits.  The alternating machine is exactly excluded by the repair
-- (`loopM_not_absorbing`), and the repaired predicate implies the old one
-- (`PolyTime_to_weak`).
#print axioms PVNP.PolyTime_to_weak
#print axioms PVNP.loopM_not_absorbing
#print axioms PVNP.PolyTimeWeak_all
#print axioms PVNP.InPWeak_all
#print axioms PVNP.PolyTime2Weak_all
#print axioms PVNP.InNPWeak_all
#print axioms PVNP.InPWeak_subset_PFormula_iff_all
#print axioms PVNP.NPWeak_subset_PFormula_iff_all

-- New modules (2026-12): each main theorem's footprint
#print axioms PVNP.Khrapchenko.parity_lower_bound
#print axioms PVNP.Khrapchenko.leaves_parityFormula_pow
#print axioms PVNP.Khrapchenko.leaves_parityFormula_closed
#print axioms PVNP.Khrapchenko.parity_exact_min_pow
#print axioms PVNP.Deutsch.deutsch_separation
#print axioms PVNP.bv_separation
#print axioms PVNP.DeutschJozsa.dj_separation
#print axioms PVNP.HiddenShift.hidden_shift_separation
#print axioms PVNP.Grover4.grover4_separation
#print axioms PVNP.DJBounded.quantum_vs_classical
#print axioms PVNP.encCNF_witnessLenCNF
#print axioms PVNP.orCNF_formula_of_bigPrefix
#print axioms PVNP.pinM_encCNF
#print axioms PVNP.indexM_extracts
#print axioms PVNP.mem_orCNF_iff
#print axioms PVNP.disjunctM_emits_guard
#print axioms PVNP.framedBigM_run
#print axioms PVNP.bigClauseM_run
#print axioms PVNP.hittingSet_pair
#print axioms PVNP.no_vanishing_orbit_hitting
#print axioms PVNP.mulVM_halt_content
#print axioms PVNP.PowExists_proof
#print axioms PVNP.termCountM_encC
#print axioms PVNP.g1M_hdr_accept
#print axioms PVNP.sweepWinM_cleanRun
#print axioms PVNP.cmpBudgetM_verdict_countGate
#print axioms PVNP.ScanMachineVerdict
#print axioms PVNP.TagScanVerdict
#print axioms PVNP.inpPass_verdict_gen
#print axioms PVNP.parseC_parseToks_agree

#print axioms PVNP.hittingSet2_triple
#print axioms PVNP.min_hitting_set_is_three

#print axioms PVNP.bigPrefixM_run
#print axioms PVNP.bigPrefixM_absorbing
