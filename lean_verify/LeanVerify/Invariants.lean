import LeanVerify.Transitions
namespace LeanVerify
def cobaltSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= cobaltMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
