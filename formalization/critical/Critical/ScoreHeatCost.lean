import Critical.ScoreHeatSeed

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance heatResizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β K B H : ℝ} {q r : Plan β} {m : Method q.setup} {v : Method r.setup}

/-- The clipping cost and the width can be chosen independently of the size
of the cell used to localize the probes. -/
structure HeatSource (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B H : ℝ) : Prop where
  clip : crudePrice m + 2 ≤ H
  rare : Shot.scatterPrice m + 10 ≤ H
  probes : ∃ K : ℝ, uniformWidth W φ m B zero_lt_one K ≤ m.C ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K

def sourceCost (m : Method q.setup) := max (crudePrice m + 2) (Shot.scatterPrice m + 10)

private theorem same_width (hδ : q.setup.δ = r.setup.δ)
    (ht : Room.heatReserve m = Room.heatReserve v) :
    uniformWidth W φ m B zero_lt_one K = uniformWidth W φ v B zero_lt_one K := by
  have he {δ δ' e e' : ℝ} (hd : 0 < δ) (hd' : 0 < δ') (he : 0 ≤ e) (he' : 0 ≤ e')
      (h₁ : δ = δ') (h₂ : e = e') :
      (common_window W φ hd B zero_lt_one K he).choose =
        (common_window W φ hd' B zero_lt_one K he').choose := by
    subst δ' e'
    rfl
  exact he q.setup.pos r.setup.pos (Room.heatReserve_pos m).le (Room.heatReserve_pos v).le hδ ht

theorem HeatSource.resize (hc : sourceCost v ≤ H) (hδ : q.setup.δ = r.setup.δ)
    (ha : amplification m = amplification v) (hl : q.setup.loss.K = r.setup.loss.K)
    (hr : m.badRate = v.badRate)
    (hw : uniformWidth W φ v B zero_lt_one K ≤ m.C)
    (hp : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    HeatSource W φ m B H := by
  have he : historyExponent m = historyExponent v := by
    rw [historyExponent,historyExponent,ha,hl]
  have h₀ : crudePrice m = crudePrice v := by
    delta crudePrice
    rw [hr,he]
  have h₁ : Shot.scatterPrice m = Shot.scatterPrice v := by
    rw [Shot.scatterPrice,Shot.scatterPrice,he,h₀]
  have h₂ : Room.heatReserve m = Room.heatReserve v := by
    rw [Room.heatReserve,Room.heatReserve,he,h₀]
  rw [sourceCost,max_le_iff] at hc
  refine ⟨?_,?_,K,?_,hp⟩
  · rw [h₀]
    exact hc.1
  · rw [h₁]
    exact hc.2
  rw [same_width hδ h₂]
  exact hw

end Critical.Shield.Method.Vary.Gauge


