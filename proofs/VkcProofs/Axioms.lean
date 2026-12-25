import VkcProofs.Int128
import VkcProofs.Random
import VkcProofs.Phase
import VkcProofs.Dispatch

/-! Prints the axioms of every theorem of the project. `tools/lean_check.sh` fails when one of them is outside
{propext, Classical.choice, Quot.sound}. Keep the list in step with the theorems of the other files. -/
#print axioms VkcProofs.Int128.Wval
#print axioms VkcProofs.Int128.Sval
#print axioms VkcProofs.Int128.add128_carry_iff
#print axioms VkcProofs.Int128.add128_val
#print axioms VkcProofs.Int128.sub128_add
#print axioms VkcProofs.Int128.sub128_exact
#print axioms VkcProofs.Int128.and_mask
#print axioms VkcProofs.Int128.shr_eq
#print axioms VkcProofs.Int128.shl32_eq
#print axioms VkcProofs.Int128.or_disjoint
#print axioms VkcProofs.Int128.mul128_exact
#print axioms VkcProofs.Int128.shift_counts_in_range
#print axioms VkcProofs.Int128.shl_core
#print axioms VkcProofs.Int128.pow_split
#print axioms VkcProofs.Int128.shl64_eq
#print axioms VkcProofs.Int128.shl128_val
#print axioms VkcProofs.Int128.shr128_val
#print axioms VkcProofs.Random.consts_coprime
#print axioms VkcProofs.Random.mulw_injective
#print axioms VkcProofs.Random.xorshift_injective
#print axioms VkcProofs.Random.xorshift_lt
#print axioms VkcProofs.Random.mulw_lt
#print axioms VkcProofs.Random.mix64_injective
#print axioms VkcProofs.Random.randomU64_injective_in_counter
#print axioms VkcProofs.Random.unit_integer_below_2_53
#print axioms VkcProofs.Random.half_not_integer
#print axioms VkcProofs.Random.gauss_u_can_be_one
#print axioms VkcProofs.Random.gauss_u_below_one
#print axioms VkcProofs.Phase.phase_split
#print axioms VkcProofs.Phase.gang_range
#print axioms VkcProofs.Phase.split_exact
#print axioms VkcProofs.Phase.reduction_injective
#print axioms VkcProofs.Dispatch.ceilDiv_covers
#print axioms VkcProofs.Dispatch.ceilDiv_minimal
#print axioms VkcProofs.Dispatch.ceilDiv_zero_iff
#print axioms VkcProofs.Dispatch.ceilDiv_self
#print axioms VkcProofs.Dispatch.gx_pos
#print axioms VkcProofs.Dispatch.gx_le
#print axioms VkcProofs.Dispatch.every_item_has_a_thread
#print axioms VkcProofs.Dispatch.lin_injective
#print axioms VkcProofs.Dispatch.lin_lt
#print axioms VkcProofs.Dispatch.grid_bounds
#print axioms VkcProofs.Dispatch.lin_below_2_32
#print axioms VkcProofs.Dispatch.trunc32_loses
