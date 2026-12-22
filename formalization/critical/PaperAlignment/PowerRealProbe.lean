import Critical.AnnulusPointBudget
import PaperAlignment.PowerRealLeg
import FixedMass.PhysicalNonlinearPointResmoothing

noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance realProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {δ t : ℝ} (a : Contact Ω δ)


open Shield.Alarm.Mass
variable {G : KineticMatrix} {ε u : ℝ}

theorem pulse_volume (hε : 0 < ε) (x : UnitTorus) :
    volumeCost (physicalHeatVector hε x) = 1 := by
  let ν : Measure UnitTorus := volume
  letI : ν.IsNegInvariant := ⟨measurePreserving_unitTorus_neg.map_eq⟩
  have he : volumeCost (physicalHeatVector hε x) =
      ∫ y, compactTorusHeat4 1 ε (x-y) ∂ν := by
    apply integral_congr_ae
    filter_upwards [eventuallyEq_physicalHeatVector hε x] with y hy
    rw [hy,torusHeatKernel,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 1 ε (x-y) from periodHeat4Real_nonneg _ _ _)]
  rw [he,integral_sub_left_eq_self (compactTorusHeat4 1 ε) ν x,compactTorusHeat4_mass 1 hε]

def weightedProbe (hε : 0 < ε) (x : UnitTorus) : UnitTorusL2 :=
  a.a.shortGreen a.s (physicalHeatVector hε x)

theorem weightedProbe_volume (hG : matrixCube G (1/8)) (ha : a.a.ω = matrixSymbol G)
    (hε : 0 < ε) (x : UnitTorus) : volumeCost (a.weightedProbe hε x) ≤ a.S := by
  refine (Source.shortGreen_volume hG ha a.s (physicalHeatVector hε x)).trans ?_
  rw [pulse_volume,mul_one]
  exact le_rfl

theorem pulse_congr (hu : 0 < u) (ht : 0 < t) (he : u = t) (x : UnitTorus) :
    physicalHeatVector hu x = physicalHeatVector ht x := by subst u; rfl

theorem leg_probe (ht : 0 < t) (hu : t/2 ≤ a.S) (hε : 0 < ε)
    (h : 0 < u) (he : u = t + (t+ε)) (x : UnitTorus) :
    a.physicalLeg ht hu (torusFourierHeat t ht.le (a.weightedProbe hε x)) =
      physicalHeatVector h x := by
  rw [weightedProbe,a.heat_short ht,a.leg_short ht hu,
    physicalHeatVector_add ht hε,physicalHeatVector_add ht (add_pos ht hε)]
  exact pulse_congr _ h he.symm x

def legged (ht : 0 < t) (hu : t/2 ≤ a.S) (V : UnitTorusOperator) : UnitTorusOperator :=
  ((a.base^2:ℝ):ℂ) • ((a.physicalLeg ht hu).adjoint * V * a.physicalLeg ht hu)

theorem continuous_legged (ht : 0 < t) (hu : t/2 ≤ a.S) :
    Continuous (a.legged ht hu) := by unfold legged; fun_prop

theorem legged_entry (ht : 0 < t) (hu : t/2 ≤ a.S) (V : UnitTorusOperator)
    (f g : UnitTorusL2) :
    ⟪f,a.legged ht hu V g⟫_ℂ = ((a.base^2:ℝ):ℂ) *
      ⟪a.physicalLeg ht hu f, V (a.physicalLeg ht hu g)⟫_ℂ := by
  simp only [legged,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

theorem legged_probe (ht : 0 < t) (hu : t/2 ≤ a.S) (hε : 0 < ε) (h : 0 < u)
    (he : u = t + (t+ε)) (V : UnitTorusOperator) (x y : UnitTorus) :
    ⟪torusFourierHeat t ht.le (a.weightedProbe hε x),
      a.legged ht hu V (torusFourierHeat t ht.le (a.weightedProbe hε y))⟫_ℂ =
    ((a.base^2:ℝ):ℂ) * physicalHeatSmoothedKernel h V (x,y) := by
  rw [a.legged_entry,a.leg_probe ht hu hε h he,a.leg_probe ht hu hε h he]
  rfl

end Critical.Trajectory.FirstContact.Contact
end
