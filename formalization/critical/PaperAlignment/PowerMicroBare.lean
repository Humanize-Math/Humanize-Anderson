import PaperAlignment.PowerMicroStage
import PaperAlignment.PowerSigmaCross

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open scoped ContinuousMap
variable (h : s.Room w)
def bareCut (z : ℕ → Ω) : C(UnitTorus, ℂ) :=
  clampedPotential B h.data.i.strength h.data.i.ε
    (φ.sample (Seed.copy W 0) h.data.i.ε z)

theorem bare_zero (z : ℕ → Ω) :
    s.potentialAt 0 w z = -torusMultiplication
      (h.bareCut z - ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ)) := by
  let V (t : Fin (0+2) → FieldSample) := clampedPotential B h.data.i.strength h.data.i.ε (t 0) -
    ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ)
  rw [← h.restored_read]
  have he : h.deck 0 (restore W z) 0 = φ.sample (Seed.copy W 0) h.data.i.ε z :=
    restore_field W φ h.data.i z
  change -torusMultiplication (V (h.deck 0 (restore W z))) = _
  unfold V
  rw [he]
  rfl

theorem bare_change (z z' : ℕ → Ω) :
    s.potentialAt 0 w z' - s.potentialAt 0 w z =
      torusMultiplication (h.bareCut z - h.bareCut z') := by
  rw [h.bare_zero,h.bare_zero,neg_sub_neg]
  let C := ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ)
  ext1 u
  rw [ContinuousLinearMap.sub_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (torusMultiplication (h.bareCut z-C) u)
    (torusMultiplication (h.bareCut z'-C) u),torusMultiplication_coe (h.bareCut z-C) u,
    torusMultiplication_coe (h.bareCut z'-C) u,torusMultiplication_coe (h.bareCut z-h.bareCut z') u]
    with y he h₁ h₂ h₃
  change (torusMultiplication (h.bareCut z-C) u - torusMultiplication (h.bareCut z'-C) u) y = _
  rw [he,Pi.sub_apply,h₁,h₂,h₃]
  simp only [ContinuousMap.sub_apply]
  ring

variable [HeatRatio]
open Board.Green
theorem micro_cross (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k) (z z' : ℕ → Ω)
    (hs : s.potentialAt k w z - s.potentialAt k w z' =
      s.potentialAt 0 w z - s.potentialAt 0 w z') (p : UnitTorus × UnitTorus) :
    let b := h.contact hk ht
    physicalHeatSmoothedKernel (ratioCold b) (b.field z-b.field z') p =
      ⟪b.G z' (ratioSource b p.1),torusMultiplication (h.bareCut z - h.bareCut z')
        (b.G z (ratioSource b p.2))⟫_ℂ := by
  intro b
  have hh : b.b.V z' - b.b.V z = torusMultiplication (h.bareCut z - h.bareCut z') := by
    change (h.stage k).V (restore W z') - (h.stage k).V (restore W z) = _
    rw [← h.potential,← h.potential,← h.bare_change]
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hs).trans (neg_sub _ _))
  rw [cross_differenceRatio,b.b.symmetric,← inner_sub_right,Sample.apply,Sample.apply,
    add_sub_add_left_eq_sub,← ContinuousLinearMap.sub_apply,hh]
  rfl

end Critical.Shield.Method.Vary.Gauge.Room
end
