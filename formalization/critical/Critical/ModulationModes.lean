import Critical.ModulationEstimate
import Critical.BornReading

/-! The two commuting characters for the physical Fourier test. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modModesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modModesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)


def phase (k : I) := torusFourierMonomial (L := 1) k

def shift (k : I) : Op := torusMultiplication (phase k)

theorem shift_apply (j : I) :
    shift k (torusOperatorMode 1 j) = torusOperatorMode 1 (k+j) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (phase k) (torusOperatorMode 1 j),
    torusOperatorMode_coe (L := 1) j,torusOperatorMode_coe (L := 1) (k+j)]
    with x h₁ h₂ h₃
  rw [shift,h₁,h₂,h₃]
  simp only [phase,torusFourierMonomial,ContinuousMap.coe_mk,torusOperatorModeFn,
    inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,fourier_add,Finset.prod_mul_distrib]

theorem shift_dual (u v : H) :
    ⟪shift (-k) u,v⟫_ℂ = ⟪u,shift k v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe (phase (-k)) u,torusMultiplication_coe (phase k) v]
    with x hu hv
  have he : phase (-k) x = conj (phase k x) :=
    congrArg (fun f : FieldSample => f x) (torusFourierMonomial_neg k)
  rw [shift,shift,hu,hv,he,RCLike.inner_apply,RCLike.inner_apply,map_mul,starRingEnd_self_apply]
  ring

theorem shift_repr (u : H) (j : I) :
    (torusOperatorFourierBasis 1).repr (shift k u) (k+j) =
      (torusOperatorFourierBasis 1).repr u j := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← shift_dual,
    torusOperatorFourierBasis_apply,shift_apply,neg_add_cancel_left,torusOperatorFourierBasis_apply]

theorem shift_price (T : Op) :
    secondPair (shift (-k)) (shift k) 1 T (torusOperatorMode 1 k) (torusOperatorMode 1 (-k)) =
      ⟪torusOperatorMode 1 (-k),T (torusOperatorMode 1 (-k))⟫_ℂ -
      2*⟪torusOperatorMode 1 0,T (torusOperatorMode 1 0)⟫_ℂ +
      ⟪torusOperatorMode 1 k,T (torusOperatorMode 1 k)⟫_ℂ := by
  simp only [secondPair,ContinuousLinearMap.one_apply,shift_apply,
    neg_add_cancel,add_neg_cancel,add_zero]

theorem shift_commutes (F : FieldSample) :
    bracket (shift k) (torusMultiplication F) = 0 := by
  rw [bracket,sub_eq_zero]
  ext u : 1
  apply Lp.ext
  filter_upwards [torusMultiplication_coe F (shift k u),
    torusMultiplication_coe (phase k) (torusMultiplication F u),
    torusMultiplication_coe F u, torusMultiplication_coe (phase k) u] with x h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,h₁,shift,h₂,h₃,h₄]
  ring

end Critical.Trajectory.FirstContact.Outer.Modulation
