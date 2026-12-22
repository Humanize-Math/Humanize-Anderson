import PaperAlignment.CommonMatrix
import PaperAlignment.CommonPrescribedHeat
import Critical.BornDefect

noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ContinuousMap
local instance commonPhiBornExposureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Trajectory.FirstContact
namespace Exposure
variable {Z : Type} [MeasurableSpace Z] {s δ : ℝ} {M D : KineticMatrix}
  {hD : matrixCube D (1/8)} (p : Exposure Z hD s δ) (hM : matrixCube M (1/8))

/-- Bounded difference of the two screeners. Its sign is chosen
so that the physical matrix can be used as reference in the expansion. -/
def screenShift (hD : matrixCube D (1/8)) (hM : matrixCube M (1/8)) (s : ℝ) :=
  (matrixHeat D hD).L s - (matrixHeat M hM).L s

theorem shift_price {e : ℝ} (he : 0 ≤ e)
    (hu : ∀ i j, |D i j - M i j| ≤ e) :
    time s * ‖screenShift hD hM s‖ ≤ 128*e := by
  have hh := Reset.matrix_measurement hD hM (time_pos s) he hu
  rw [time, Screen.corr_radius _ (Real.exp_pos _), Screen.corr_radius _ (Real.exp_pos _),
    Real.log_exp,neg_neg] at hh
  exact (le_div_iff₀' (time_pos s)).mp hh

def adjusted : Modes.Sample Z where
  ref := p.bare.ref
  V z := p.bare.V z + screenShift hD hM s
  meas u := (show Continuous (fun v : UnitTorusL2 => v + screenShift hD hM s u) from
    continuous_id.add continuous_const).measurable.comp (p.bare.meas u)
  symm z u v := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      inner_add_left,inner_add_right,p.bare.symm,screenShift,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,
      inner_sub_right,sym_L,sym_L]

theorem adjusted_screen (z : Z) :
    (matrixHeat M hM).screened s ((p.adjusted hM).A z) =
    (matrixHeat D hD).screened s (p.bare.A z) := by
  ext u : 1
  rw [screened_apply,screened_apply,Sample.apply,Sample.apply]
  change p.bare.ref.D u + (p.bare.V z + screenShift hD hM s) (u:UnitTorusL2) + _ = _
  rw [screenShift,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  abel

def physicalContact (hp : p.bare.ref.D = (matrixKinetic M hM).D) : Contact Z δ where
  s := s
  b := p.adjusted hM
  a := matrixHeat M hM
  principal := hp.trans (matrixKinetic_eq_heat hM)
  pos := p.pos
  gap z u := by rw [adjusted_screen]; exact p.gap z u

theorem contact_inverse (hp : p.bare.ref.D = (matrixKinetic M hM).D) (z : Z) :
    (p.physicalContact hM hp).G z = p.resolved z := by
  apply ((p.physicalContact hM hp).inverse z).unique
  change IsDomainInverse ((matrixHeat M hM).screened s ((p.adjusted hM).A z)) _
  rw [p.adjusted_screen]
  exact p.inverse z

end Exposure
end Critical.Shield.Prescribed
