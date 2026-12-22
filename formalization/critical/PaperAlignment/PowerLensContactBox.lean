import PaperAlignment.PowerLensContactSmooth
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactBox : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal
variable {r κ D : ℝ} {a v o : ℕ}

theorem contact_box (hi : i ≤ endIndex) (X : TangentV) (hs : MeasurableSet S)
    (hb : ∀ p : PT, Bound ν₀ 128 (S.indicator (d.briefWarmEntry hσ hi X p)) H)
    (hr : 0 < r) (hk : 0 < κ) (hD : 0 ≤ D) (p : PT) :
    Bound ν₀ 128 (S.indicator (d.briefBoxProbe hσ hi X p r κ D))
      (D * (radialCost (show 0 < κ/4 by positivity))^2 * H) := by
  let V := stripEnvelope p r κ (D/r^8)
  let U := stripBox p (A^3*r)
  have he : MeasurableSet U := stripBox_meas p _
  have hv : Continuous V := by unfold V stripEnvelope; fun_prop
  have hn : ∀ u, 0 ≤ V u := by intro u; unfold V stripEnvelope; positivity
  have hi' : Integrable V ν₂ := strip_envelope_int p r κ _
  have ht := d.contact_integrated_row hσ hi X hs hb
    (w₀:=U.indicator V) (fun u => indicator_nonneg (fun t _ => hn t) u)
    (hv.measurable.indicator he) (hi'.indicator he)
  refine ht.mono (mul_le_mul_of_nonneg_right ?_ (hb p).pos)
  refine le_trans (integral_mono (hi'.indicator he) hi' ?_) (strip_mass hD hr hk p)
  intro u
  by_cases hu : u ∈ U
  · exact (indicator_of_mem hu _).le
  · rw [indicator_of_not_mem hu]
    exact hn u

variable [HeatRatio]
theorem LensEarlyControl.box {d : Board s w N θ M} (h : d.LensEarlyControl hσ X H a v o)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hyw : rad k ≤ A^a*rad i)
    (h₁ : y ≤ -β*A) (h₂ : 16*A^2*rad i ≤ Real.exp y/A^20)
    {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)) (hI : (I.card:ℝ) ≤ A^o)
    (hT : ∀ i ∈ I, d.ScaleGate y (T i))
    (hr : 0 < r) (hκ : 0 < κ) (hD : 0 ≤ D) (p : PT) :
    Bound ν₀ 128 ((⋃ i ∈ I, T i).indicator (d.briefBoxProbe hσ hi X p r κ D))
      (D*(radialCost (show 0 < κ/4 by positivity))^2*((A^v)⁻¹*d.mildFullMajor hσ X H k)) := by
  have hs : MeasurableSet (⋃ i ∈ I, T i) := by
    refine MeasurableSet.biUnion I.countable_toSet (fun i hi => ?_)
    rcases hT i hi with ⟨j,hj,ht,p,ht'⟩ | ⟨j,hj,_,i',ht'⟩
    · rw [ht']
      exact measurableSet_lt measurable_const (entry_measRatio _ _ _)
    · rw [ht']
      let g := d.room.self_of_nhds
      exact m.readMask_meas W φ g.data.i s.grid B g.data.c g.data.kinetic g.symbol
        s.rolling_good.2.1.1 j i'
  exact d.contact_box hσ hi X hs (fun q => h hi hk hyw y h₁ h₂ q I T hI hT) hr hκ hD p

end Board
end Gauge
end Critical.Shield.Method.Vary
end
