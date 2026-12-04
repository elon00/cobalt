import LeanVerify.Invariants
namespace LeanVerify
theorem cobalt_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : cobaltMint st amt val = none := by
  simp [cobaltMint, hLock]

theorem cobalt_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * cobaltUnitCostWei) : cobaltMint st amt val = none := by
  unfold cobaltMint
  simp [Nat.not_le_of_lt hUnder]

theorem cobalt_zero_owner_rejected (st : ContractState) :
    cobaltAcceptOwner st 0 = none := by
  simp [cobaltAcceptOwner]
end LeanVerify
