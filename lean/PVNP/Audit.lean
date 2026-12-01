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
#print axioms PVNP.evenLen_inNP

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
#print axioms Legendre.autocorrNat_sum
#print axioms Legendre.autocorrNat_zero
#print axioms Legendre.sum_sq_of_legendre
#print axioms Legendre.seqSum_sq_eq_one
#print axioms Legendre.seqSum_eq_one_or_neg_one
