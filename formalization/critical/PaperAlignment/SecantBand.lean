import PaperAlignment.SecantMargins
import PaperAlignment.SecantProfiles

import Critical.FastClampMesh

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantBandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}

/-- Only the bounds for pairs of Fourier columns are needed in the
measurement segment. The two box conditions follow from the moving endpoint. -/
structure StripBands (μ : Measure (Space Ω)) (S : Meter.Table (Space Ω)) (a b : Coordinates.Kinetic)
    (Z N D ξ : ℝ) where
  α : ℝ
  γ : ℝ
  price : Meter.shellConstant*α ≤ D*N^ξ
  fee : Meter.shellConstant*γ ≤ D*N^(2*ξ)*(Z/N)
  band : Meter.SegmentBandBounds μ (S.d S.n) (S.t S.n) a b (S.P S.n) N α γ

theorem StripBands.cumulants (h : StripBands μ₀ S a m₀ Z N D₀ ξ)
    (hv : S.Valid a) (hg : Meter.SegmentSafe (S.d S.n) (S.t S.n) a m₀ V)
    (hw : ArcMargins D₀ K N δ ξ) (hn : 1 ≤ N) (hz : 0 < Z)
    (hm : ‖m₀-a‖ ≤ 2*N^(-ε)) (ha : ‖a‖ ≤ 1/Real.sqrt N)
    (hξ : ξ+δ ≤ ε) (hδ : 0 ≤ δ)
    (hc : Meter.Control d C) (hD : 2*d ≤ D₀) (hH : H ≤ K)
    (h₂ : Meter.Finish μ₀ (S.d S.n) (S.t S.n) a U (S.P S.n) Z N d η H)
    (he : C*(1+H)*η ≤ K*N^(-δ)) :
    Meter.SegmentCumulants μ₀ D₀ N Z ξ (S.t S.n) a m₀ (S.d S.n) (S.P S.n) := by
  have hn' := zero_lt_one.trans_le hn
  have h₀ := hc.positive
  have hd : 0 < D₀ := by linarith only [hD,h₀]
  have hH₀ := (norm_nonneg _).trans h₂.direction
  have hη : η ≤ K*N^(-δ) := by
    rcases le_total η 0 with h₁|h₁
    · exact h₁.trans (mul_nonneg (hH₀.trans hH) (by positivity))
    exact (le_mul_of_one_le_left h₁ (one_le_mul_of_one_le_of_one_le hc.large
      (le_add_of_nonneg_right hH₀))).trans he
  have hf := arc_displacement hn hd hξ hm
  have hu : 2/D₀ ≤ 1/d := (div_le_div_iff₀ hd h₀).mpr (by rw [one_mul]; exact hD)
  have hlo := h₂.model.1.1
  have hup := h₂.model.1.2
  change 1/d ≤ N*Meter.primary μ₀ (S.d S.n) (S.t S.n) a at hlo
  change N*Meter.primary μ₀ (S.d S.n) (S.t S.n) a ≤ d at hup
  refine h.band.cumulants hg (hv.marked S.n le_rfl) hn' hz h₂ h.price h.fee ?_ ?_ ?_ ?_
  · have hh := hη.trans (mul_le_of_le_one_right (hH₀.trans hH)
      (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hδ)))
    linarith only [hh,hH,hw.width]
  · rw [show (2:ℝ)/D₀ = 1/D₀+1/D₀ by ring] at hu
    exact (add_le_add le_rfl (hf.trans hw.lower)).trans (hu.trans hlo)
  · have hh : 1/D₀ ≤ 1/d := one_div_le_one_div_of_le h₀ (by linarith only [hD,h₀])
    exact (add_le_add hup (((hf.trans hw.lower).trans hh).trans (hlo.trans hup))).trans
      (by linarith only [hD])
  exact (add_le_add (add_le_add ha hη) hf).trans hw.small

end Gauge
end Critical.Shield.Method.Vary
