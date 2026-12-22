import PaperAlignment.CommonSegmentOrbitRanges
import Critical.AdaptiveSensorWindows
import Critical.TransitGateActual

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentConstructionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {b : ℝ}



namespace Parameters
variable (p : Parameters α b β) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (B : ℝ)


open Gauge Gauge.Board

theorem candidate_full_width (d : Direct.List) (n : ℕ) :
    let m := (p.heatCandidate φ W B d n)
    frozenWidth W φ m B zero_lt_one (p.weightBound φ) ≤ m.C := by
  intro m
  have he : Room.heatReserve m = Room.heatReserve (p.base φ) := by
    have hh : historyExponent m = historyExponent (p.base φ) :=
      p.candidate_history φ W B d n
    rw [Room.heatReserve,Room.heatReserve,hh,p.candidate_crude φ W B d n]
  have equal {δ δ' e e' : ℝ} (hd : 0 < δ) (hd' : 0 < δ') (he : 0 ≤ e) (he' : 0 ≤ e')
      (h₁ : δ = δ') (h₂ : e = e') :
      (frozen_window W φ hd B zero_lt_one (p.weightBound φ) he).choose =
        (common_window W φ hd' B zero_lt_one (p.weightBound φ) he').choose := by
    subst δ' e'
    rfl
  have h : frozenWidth W φ m B zero_lt_one (p.weightBound φ) =
      uniformWidth W φ (p.base φ) B zero_lt_one (p.weightBound φ) :=
    equal (p.heatSeed φ W B).setup.pos p.referencePlan.setup.pos
      (Room.heatReserve_pos m).le (Room.heatReserve_pos (p.base φ)).le rfl he
  rw [h]
  exact (le_max_left _ _).trans (le_max_right _ _)

end Parameters
end Critical.Shield.Alarm.Selection

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance commonSegmentConstructionChartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))


open Method.MeanPath Method.Vary Alarm.Selection Gauge Gauge.Board
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem paper_orbit_ranges {α b β ξ δ : ℝ} (p : Parameters α b β)
    (hξ : 0 < ξ) (hu : ξ ≤ 1/100000) (hd : δ < 1/200) (hd₀ : 0 ≤ δ) :
    ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop,
      ∀ C ≥ (0:ℝ), ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → M ≤ 2*N →
        ∀ g : Gauge W φ (p.heatCandidate φ W B l n) B M,
          Nonempty (OrbitRange g (-N/100) N J R δ ξ C) := by
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W ht,
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hs hr he hpos l
  filter_upwards [calibrated_heat φ W p ht le_rfl hpos l,hr l] with n hc hr
  obtain ⟨hc,_⟩ := hc
  obtain ⟨family⟩ := hc.family
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hg := gate_gauges m hc.step he
  have hw := (hs l n).adaptive_windows hr (p.candidate_full_width φ W B l n) hc.screens
    hpos family hc.basis.normalized ht hh hc.gap.le p.tiny hg hξ hu
  filter_upwards [hw,eventually_ge_atTop (0:ℝ)] with R hR h₀
  exact orbit_ranges hR family p.tiny hpos h₀ hd hd₀ hξ (by linarith only [hu])

#print axioms paper_orbit_ranges
end Critical.Trajectory.Chart
