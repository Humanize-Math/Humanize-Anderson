import PaperAlignment.CommonPrescribedDirection
import PaperAlignment.CommonPrescribedRisk
import PaperAlignment.CommonPrescribedPaid
import PaperAlignment.CommonPrescribedL2

/-! No differentiability or second-moment hypotheses on the physical
path. Only the Gaussian transport, the integrated terminal estimate,
and the frequency of switch failures are used here. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 250000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
variable {Γ I U : Type} [MeasurableSpace Γ] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [CompleteSpace U] {ν : Measure Γ} [IsFiniteMeasure ν]
open RollingNoise.Six

def physicalCharge (m : Method q.setup) (n : ℝ) (x v : State) :=
  Real.exp (Gauge.historyExponent m*n)^2 * Real.exp (2*n)^14 * speed x v ^ 2

namespace Interior
variable {h : Interior a L x} {hl : 1 < L} {hu : L < n+2}
  {hₐ : matrixCube Gₐ (1/8)} {j : ℕ} {hj : j ≤ a.grid.k} {hs : -s ∈ a.grid.arc j}
  {ρ E D : ℝ} {hρ : 0 < ρ}

structure Trial (h : Interior a L x) (hl : 1 < L) (hu : L < n+2)
    (hₐ : matrixCube Gₐ (1/8)) (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)
    (ν : Measure Γ) (I U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (v : State) (hρ : 0 < ρ) (E D σ : ℝ) where
  R : ℝ
  b : Tangent.Motion (Space Ω) Γ I U
  J : Space Ω → U →L[ℝ] Operator
  transport : (h.allowed.view hₐ hj hs).Transport (Method.supply P) b ν J R
  Z : (ℕ → Ω) → Gauge.Scales n
  coupled : Coupled φ (Seed.copy W 0) Z
  final :
    let S := smoothing hₐ s hρ
    let r := h.plane hl hu hₐ
    let V := r.jet j (direction x v) Z
    let H z := ‖S * ((h.allowed.view hₐ hj hs).motion z v (V z) + J z (b.average ν z)) * S‖
    IntegrableOn H (r.safe j) (Method.supply P) ∧ (∫ z in r.safe j, H z ∂(Method.supply P)) ≤
      Real.exp (2*s) * D
  rare :
    let w := R^2 * (ν.real univ *
      ∫ u, ‖b.raw u.2 u.1‖^2 ∂(Method.supply P).prod ν)
    (Method.supply P).real ((h.plane hl hu hₐ).safe j)ᶜ *
      Exposure.allowance s (10*q.setup.δ) σ (q.setup.potential/a.startTime)
        E (physicalCharge m n x v) w v ≤ Real.exp (-n/5)

def Trial.regular (d : h.Trial hl hu hₐ hj hs ν I U v hρ E D σ) :
    Exposure.RegularTrial Q₀ (h.path hₐ hj hs v) ν I U v hρ (q.setup.potential/a.startTime)
      E n D σ (physicalCharge m n x v) := by
  let r := h.plane hl hu hₐ
  refine ⟨d.R,d.b,d.J,?_,r.safe j,r.safe_meas hj,r.jet j (direction x v) d.Z,?_,?_,d.rare⟩
  · rw [h.path_zero]
    exact d.transport
  · intro u ht
    filter_upwards [ae_restrict_of_ae (h.differential v hl hu hₐ hj hs d.coupled ht),
      ae_restrict_mem (r.safe_meas hj)] with z hz hg
    exact hz (r.safe_good hg)
  rw [h.path_zero]
  exact d.final

def Trial.batch (d : h.Trial hl hu hₐ hj hs ν I U v hρ E D σ) (p : a.Account (Real.exp (2*n))) :
    Exposure.BatchTrial Q₀ (h.path hₐ hj hs v) ν I U v hρ (q.setup.potential/a.startTime) E n D σ :=
  d.regular.batch a.pos (by unfold physicalCharge; positivity) (h.increments v hl hu hₐ hj hs p)

#print axioms Trial.batch
end Interior
end Critical.Shield.Prescribed
