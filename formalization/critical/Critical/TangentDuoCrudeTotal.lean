import Critical.AnnulusEvenCore
import Critical.AnnulusEvenCap
import Critical.TransitPointBlock

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Set
open scoped ENNReal
variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {C D : ℝ} {S E : Set α}

theorem Capped.crude_total (hp : p ≠ 0) (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hs : Capped (μ.restrict (S ∩ Eᶜ)) p f C) (he : Capped (μ.restrict E) p f D) :
    Capped (μ.restrict S) p f (C+D) := by
  obtain ⟨U,hU,hu⟩ := hs
  obtain ⟨W,hW,hw⟩ := he
  have ht := hS.inter hE.compl
  refine ⟨_,((hU.indicator ht).add (hW.indicator hE) hp).mono_measure
    Measure.restrict_le_self,?_⟩
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae ((ae_restrict_iff' ht).mp hu),
    ae_restrict_of_ae ((ae_restrict_iff' hE).mp hw)] with z hz h₁ h₂
  by_cases h : z ∈ E
  · rw [indicator_of_mem h,indicator_of_not_mem (show z ∉ S ∩ Eᶜ from fun h' => h'.2 h),zero_add]
    exact h₂ h
  · rw [indicator_of_not_mem h,indicator_of_mem (show z ∈ S ∩ Eᶜ from ⟨hz,h⟩),add_zero]
    exact h₁ ⟨hz,h⟩

theorem Capped.crude_upper (h : Capped μ 128 f D) :
    eLpNorm f 128 μ ≤ ENNReal.ofReal D := by
  obtain ⟨Y,hY,hy⟩ := h
  have hu : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖Y z‖ := hy.mono fun z hz => hz.trans (le_abs_self _)
  exact (eLpNorm_mono_ae hu).trans (by simpa using hY.upper)

end Critical.Tangent.Even

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointCrudeTotalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}

open Shot
open scoped ContinuousMap

open VaryMatrix

namespace Shot
open Tangent Tangent.Match Tangent.Even
open Lifts (MatrixData)
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem crude_total {t : ℝ} (p : s.Shot t) (h : s.Room w)
    {r : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}
    {E : Set (ℕ → Ω)} (hE : MeasurableSet E) {Y Z : ℝ}
    (hs : ∀ u, Capped ((ν₀).restrict (h.safe (s.grid.firstFace t) ∩ Eᶜ)) 128
      (p.blockEntry h r X U u) Y)
    (he : ∀ u, Capped ((ν₀).restrict E) 128 (p.blockEntry h r X U u) Z) :
    (p.blockNorm h r X U).toReal ≤ Y + Z := by
  have hc := fun u => Capped.crude_total (by decide) (h.safe_meas p.bound) hE (hs u) (he u)
  exact ENNReal.toReal_le_of_le_ofReal (hc (0,0)).pos (iSup_le fun u => (hc u).crude_upper)

end Shot
end Gauge
end Critical.Shield.Method.Vary
