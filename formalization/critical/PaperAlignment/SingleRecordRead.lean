import PaperAlignment.SingleRecordPower
import PaperAlignment.SingleMeter
import Critical.SpatialTop

/-! Part II, §19. Exact identities at zero momentum for the new and old
measurement matrices. The Hamiltonian is identical for both measurements. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance singleRecordReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
variable {L c w : ℝ}
open LinearFlow LinearFlow.Meter

theorem measure_original (p : Reference y) (hx : ‖kinetic x‖ ≤ 1/8)
    (ha : y.a.ω = matrixSymbol (G x)) (he : p.heat = y.a) :
    p.measureAt p.G 0 = Alarm.Kernel.constant y.field := by
  rw [measure_zero p hx ha]
  have hr (w : Space Ω) : p.R w = y.G w := by
    have hu := p.inverse w
    rw [Reference.operator,he] at hu
    exact hu.unique (y.inverse w)
  have hv (w : Space Ω) : p.changed.b.V w = y.b.V w := by
    change y.b.V w + (p.heat.L y.s - y.a.L y.s) = _
    rw [he,sub_self,add_zero]
  have hf : p.changed.field = y.field := by
    funext w
    rw [Contact.field,Contact.field,hv,p.changed_G,hr]
  rw [hf]

theorem measure_isotropic (p : Reference y) (hp : p.G = 1) (s : Readout.Schedule c) (j : ℕ)
    (ht : y.S = (s.d j)^2) :
    terminalEntry s j y.b.A = p.measureAt p.G 0 := by
  have he : p.heat = Screen.iso := by
    rw [Spatial.iso_eq]
    unfold Reference.heat
    congr 1
  have hL : p.heat.L y.s = freeCorrection 1 ((s.d j)^2) zero_lt_one
      (sq_pos_of_pos (s.hd j)) := by
    rw [← y.corr_eq,he,ht,Screen.corr_iso]
  have hR (w : Space Ω) : IsDomainInverse (s.physicalOrigin j (y.b.A w)) (p.R w) := by
    have hh := p.inverse w
    rw [Reference.operator,screened,hL] at hh
    exact hh
  have hK : 0 < (s.data j).K := by
    rw [s.K_formula]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos (s.hd j))))
  have hcoef : Reference.coefficient y.S p.G 0 = (s.data j).K⁻¹ := by
    have hh := Reference.symbol_prod y.positive (show (0:ℝ) < 1 from zero_lt_one)
    rw [mul_one] at hh
    apply mul_right_cancel₀ hK.ne'
    rw [inv_mul_cancel₀ hK.ne',Reference.coefficient,zero_symbol,s.K_formula,←ht]
    exact hh
  funext w
  rw [terminalEntry,s.physical_observation j _ w (hR w),Reference.measureAt,hcoef]
  change ((s.data j).K⁻¹)^2 * (Meter.entry zeroMode (p.R w) - (s.data j).K) =
    ((s.data j).K⁻¹)^2 * Meter.entry zeroMode (p.R w) - (s.data j).K⁻¹
  rw [mul_sub,sq,mul_assoc _ _ (s.data j).K,inv_mul_cancel₀ hK.ne',mul_one]

end Comparison
end Critical.Shield.Reset
