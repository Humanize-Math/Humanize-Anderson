import Critical.TransitFilteredBill
import Critical.TransitFilteredScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredCoreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open Tangent.Even
open scoped ENNReal
variable {S : Set Ω} {τ n M E C D : ℝ} {T : Ω → UnitTorusOperator}
local notation "ν" => (Measure.restrict (P : Measure Ω) S)

/-- The bare norm is only used for the exponentially small errors from the
cutoff. The useful small price is measured on the heated entries. -/
structure FilteredCost (μ : Measure Ω) (ht : 0 < τ) (T : Ω → UnitTorusOperator)
    (C D : ℝ) : Prop where
  operator : Bound μ 32 T C
  dpos : 0 ≤ D
  entries : ∀ x, eLpNorm (fun z => physicalHeatSmoothedKernel ht (T z) x)
    ((2*16:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal D

variable {μ ξ : Measure Ω} {ht : 0 < τ}

theorem FilteredCost.congr (h : FilteredCost μ ht T C D) {U : Ω → UnitTorusOperator}
    (hu : T =ᵐ[μ] U) : FilteredCost μ ht U C D := by
  refine ⟨h.operator.major (h.operator.measured.congr hu) (hu.mono fun _ hz =>
    (congrArg norm hz.symm).le),h.dpos,fun x => ?_⟩
  exact (eLpNorm_congr_ae (hu.symm.mono (fun _ hz =>
    congrArg (fun V => physicalHeatSmoothedKernel ht V x) hz))).trans_le (h.entries x)

theorem FilteredCost.restrict (h : FilteredCost μ ht T C D) (hμ : ξ ≤ μ) :
    FilteredCost ξ ht T C D :=
  ⟨h.operator.mono_measure hμ,h.dpos,fun x =>
    (eLpNorm_mono_measure _ hμ).trans (h.entries x)⟩

theorem FilteredCost.mono (h : FilteredCost μ ht T C D) {C' D' : ℝ}
    (hc : C ≤ C') (hd : D ≤ D') : FilteredCost μ ht T C' D' :=
  ⟨h.operator.mono hc,h.dpos.trans hd,fun x =>
    (h.entries x).trans (ENNReal.ofReal_le_ofReal hd)⟩

theorem FilteredCost.flat (h : FilteredCost ν ht T C D) (hm : 0 ≤ M) (he : 0 ≤ E)
    (hp : M^2*D + (E*(2*M+E) + 4*Real.exp (-(n^2)/3200)*M*(M+E))*C ≤ B) :
    ∃ p : Pulse P S 16 B, ∀ᵐ z ∂ν, ∀ {R : Set UnitTorus} {c : ℝ}
      {U : UnitTorus → UnitTorusL2}, 1 ≤ c →
      (∀ x, ∀ᵐ u ∂(volume : Measure UnitTorus),
        ‖U x u‖ ≤ readingCost ht n M E (T z)) → p.dominates R c z U :=
  flat_pulse (filtered_bill ht hm he h.operator h.dpos h.entries hp)

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
