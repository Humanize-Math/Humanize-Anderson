import PaperAlignment.AmplitudeAxes
import PaperAlignment.AmplitudeMatrix
import Critical.AlarmMoveForm

noncomputable section
namespace Critical.Amplitude
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open Shield Shield.Pulse
open scoped FixedMass InnerProductSpace Topology ContinuousMap
local instance orbitDomainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000


theorem repr_pull (r : Axes) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (r.pull u) k =
      (torusOperatorFourierBasis 1).repr u (r.act k) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,torusOperatorFourierBasis_apply,
    ← mode_pull r k,LinearIsometry.inner_map_map]

theorem pull_multiplication (r : Axes) {f g : C(UnitTorus, ℂ)}
    (he : ∀ x, g x = f (r.act x)) (u : UnitTorusL2) :
    torusMultiplication g (r.pull u) = r.pull (torusMultiplication f u) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe g (r.pull u),r.pull_coe (torusMultiplication f u),
    r.pull_coe u,r.act_preserving.quasiMeasurePreserving.ae (torusMultiplication_coe f u)]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,he]

theorem principal_invariant (r : Axes) (d : ℝ) (k : Grid 4) :
    matrixSymbol (principal d) (r.act k) = matrixSymbol (principal d) k := by
  simp only [matrixSymbol,principal_form,frequency_action,r.act_sq]

theorem free_pulls (r : Axes) (f : UnitTorusL2) :
    free.G (r.pull f) = r.pull (free.G f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  unfold free matrixKinetic
  rw [repr_pull,symbolGreen_repr,symbolGreen_repr,repr_pull,matrixSymbol,matrixSymbol,
    matrixForm_one,matrixForm_one,frequency_action,r.act_sq]

def pullDomain (r : Axes) (u : UnitTorusDomain) : UnitTorusDomain :=
  ⟨free.G (r.pull (free.D u)),free.inv.inDomain _⟩

theorem pullDomain_coe (r : Axes) (u : UnitTorusDomain) :
    (pullDomain r u : UnitTorusL2) = r.pull u := by
  change free.G (r.pull (free.D u)) = _
  rw [free_pulls,free.inv.inverse_apply]

theorem pullDomain_surjective (r : Axes) : Function.Surjective (pullDomain r) := by
  intro u
  refine ⟨pullDomain r.back u,Subtype.ext ?_⟩
  rw [pullDomain_coe,pullDomain_coe]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,repr_pull,r.back_act]

def Intertwines (r : Axes) (A B : Hamiltonian) : Prop :=
  ∀ u, B (pullDomain r u) = r.pull (A u)

theorem principal_intertwines (r : Axes) {d : ℝ} (hd : matrixCube (principal d) (1/8)) :
    Intertwines r (matrixKinetic (principal d) hd).D (matrixKinetic (principal d) hd).D := by
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_pull,matrixKinetic_repr,matrixKinetic_repr,pullDomain_coe,repr_pull,principal_invariant]

namespace Intertwines
variable {r : Axes} {A B : Hamiltonian} (h : Intertwines r A B)

include h in
theorem inverse {R S : UnitTorusOperator} (hR : IsDomainInverse A R)
    (hS : IsDomainInverse B S) (f : UnitTorusL2) :
    S (r.pull f) = r.pull (R f) := by
  let u : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
  have he : A u = f := hR.apply_inverse f
  have hv := hS.inverse_apply (pullDomain r u)
  rw [h,he,pullDomain_coe] at hv
  exact hv

end Intertwines
end Critical.Amplitude
