import Critical.AnnulusFreeJointReal
import Critical.MeterSandwich
import Critical.AlarmRealVector

/-! The physical inverse and its principal variation preserve the real subspace. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance annularColumnGreenBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

open Tangent.FreeSum

namespace Room

variable (h : s.Room w)

theorem real_screened (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) : Reflects ((h.contact hj hy).T z) := by
  let d := matrixKinetic h.data.G h.cube
  let a := h.contact hj hy
  have hh (u) : unitTorusL2Conjugation (d.G u) = d.G (unitTorusL2Conjugation u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold d matrixKinetic
    rw [conjugate_mode,symbolGreen_repr,symbolGreen_repr,conjugate_mode,even_matrix,map_mul,
      map_inv₀,Complex.conj_ofReal]
  have hc : PreservesReal (a.a.L a.s) := by
    intro u
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [conjugate_mode,RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,conjugate_mode,map_mul,Complex.conj_ofReal,
      show a.a.ω (-k) = a.a.ω k from even_matrix h.data.G k]
  have hr : PreservesReal ((h.stage j).V (restore W z)) :=
    ((m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).paint s.grid
      s.rolling_good.2.1.1 h.source).real_start s.grid s.rolling_good.2.1.1 h.source
      (restore W z) (PreservesReal.clip B h.data.i.strength h.data.i.ε (h.data.c-1)
        (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z))) j
  intro u
  change a.T z (unitTorusDomainConjugation u) = unitTorusL2Conjugation (a.T z u)
  rw [Contact.T,RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply]
  change ((h.stage j).A (restore W z)) (unitTorusDomainConjugation u) +
    a.a.L a.s (unitTorusL2Conjugation u) =
    unitTorusL2Conjugation (((h.stage j).A (restore W z)) u + a.a.L a.s u)
  rw [Sample.apply,Sample.apply,map_add,map_add,hr,h.kinetic_stage j,hc]
  change d.D (unitTorusDomainConjugation u) + (h.stage j).V (restore W z)
    (unitTorusL2Conjugation u) + a.a.L a.s (unitTorusL2Conjugation u) = _
  congr 2
  have he : unitTorusDomainConjugation u =
      ⟨d.G (unitTorusL2Conjugation (d.D u)),d.inv.inDomain _⟩ := by
    apply Subtype.ext
    change unitTorusL2Conjugation u = d.G (unitTorusL2Conjugation (d.D u))
    rw [← hh,d.inv.inverse_apply]
  rw [he]
  exact d.inv.apply_inverse _

theorem real_inverse (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) : PreservesReal ((h.contact hj hy).G z) := by
  let a := h.contact hj hy
  intro v
  have hh := (a.inverse z).inverse_apply
    (unitTorusDomainConjugation ⟨a.G z v,(a.inverse z).inDomain v⟩)
  rw [h.real_screened hj hy z,(a.inverse z).apply_inverse] at hh
  exact hh.symm

end Room

namespace Shot
variable (a : Contact (ℕ → Ω) β) (z : ℕ → Ω)

theorem sandwich_real (v : State) {D : UnitTorusOperator}
    (hG : PreservesReal (a.G z)) (hD : PreservesReal D) :
    PreservesReal (sandwich a z v D) := by
  have hk : PreservesReal (insertion a z v) := by
    intro f
    change unitTorusL2Conjugation (kineticJet v (lift a z f)) =
      kineticJet v (lift a z (unitTorusL2Conjugation f))
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [conjugate_mode,kineticJet_repr,kineticJet_repr,map_mul,Complex.conj_ofReal,
      even_matrix,even_matrix,lift_eq,lift_eq,← hG,conjugate_mode]
  intro f
  simp only [sandwich,ContinuousLinearMap.smul_apply,unitTorusL2Conjugation_smul,
    Complex.conj_ofReal,ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    map_add,hG _,hD _,hk _]

end Shot
end Gauge
end Critical.Shield.Method.Vary
