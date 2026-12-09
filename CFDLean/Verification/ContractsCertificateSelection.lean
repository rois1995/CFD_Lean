import CFDLean.Exec.FV.Contracts.CertificateSelection

namespace CFDLean.Exec.FV.Contracts.Certification

example : available ⟨.burgers, .firstOrder, .forwardEuler, .uniform 0⟩ =
    [.burgersDyadic, .burgersShadow] := rfl
example : available ⟨.burgers, .firstOrder, .ssprk2, .uniform 1⟩ = [] := rfl
example : available ⟨.burgers, .muscl .vanLeer, .ssprk2, .uniform 1⟩ = [.musclDyadic] := rfl
example : available ⟨.euler 2, .firstOrder, .ssprk3, .uniform 1⟩ = [.eulerDyadic] := rfl
example : available ⟨.euler 2, .firstOrder, .ssprk3, .explicit #[1,1]⟩ = [] := rfl
example : available ⟨.advection 1, .firstOrder, .forwardEuler, .uniform 1⟩ = [] := rfl

end CFDLean.Exec.FV.Contracts.Certification
