import Critical.SpatialRestartTiltBudget

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
open Warm
open TwoLoop.Return.Difference.Fourth (character)
local notation "χ" => compactTorusCharacter 1
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
variable {m w : I} {A C : ℝ} {U : Tap → Slot Ω}
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024

theorem calibrated [IsProbabilityMeasure μ] {Y : Tap → Slot Ω}
    (hy : Valid μ Y s (1/Real.sqrt N) (duoScale N σ) (allowanceScale N))
    (hh : Line μ U) (hv : bands U = slots s V) (hn : Wide N) (hs : 0 ≤ σ)
    (hv' : ∀ a, (U a).value = (Y a).value)
    (hval : spatialValue μ U = spatialValue μ Y)
    (hm : spatialMean μ U = spatialMean μ Y)
    (hd : ∀ a b, d2 μ (U a) (U b) = d2 μ (Y a) (Y b))
    (hd' : ∀ a b c, d3 μ (U a) (U b) (U c) = d3 μ (Y a) (Y b) (Y c))
    (hb : RealModes (Feed.B μ V)) : Smooth μ V s N σ := by
  obtain ⟨r,C,A,hc,ha,ht,hu,h⟩ := hy
  have hp : 1 ≤ massFactor A :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ha)
  have hn' := zero_lt_one.trans_le hn.1
  have hg : 0 ≤ 1/Real.sqrt N := by positivity
  have hσ : 0 ≤ duoScale N σ := mul_nonneg (by positivity) hs
  have hx := h.costs hc.large hc.positive ha hg hσ hu le_rfl
  let L := overhead C r*massFactor A
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le hc.one hp
  have he : allowanceScale N ≤ H :=
    Real.rpow_le_rpow_of_exponent_le hn.1 (by norm_num)
  have hL : L ≤ H := by
    change 2048000000*4000257*L^2 ≤ _ at ht
    linarith only [ht,he,hl,sq_nonneg (L-1)]
  have hp' := zero_le_one.trans hp
  obtain ⟨hq,hr,hq',hr'⟩ := costs hn hs hL
  have he₁ : Two s r (massFactor A*(1/Real.sqrt N)^2)
      (fun a b => pair μ (U a).value (U b).value) := by simpa only [hv'] using hx.second
  have he₂ : Two s r (massFactor A*(1/Real.sqrt N)*duoScale N σ)
      (fun a b => d2 μ (U a) (U b)) := by simpa only [hd] using hx.second'
  have he₃ : Three s r (massFactor A*(1/Real.sqrt N)^3)
      (fun a b c => triple μ (U a).value (U b).value (U c).value) := by
    simpa only [hv'] using hx.third
  have he₄ : Three s r (massFactor A*(1/Real.sqrt N)^2*duoScale N σ)
      (fun a b c => d3 μ (U a) (U b) (U c)) := by simpa only [hd'] using hx.third'
  have hl₁ := second hh hv hc (by positivity) (by positivity) he₁ he₂
  have hl₂ := third hh hv hc (by positivity) (by positivity) he₃ he₄
  simp only [← mul_assoc] at hl₁ hl₂
  refine ⟨second_mono hl₁ hc.positive.le hq hr,third_mono hl₂ hc.positive.le hq' hr',?_⟩
  have hj : meanWeight s (spatialValue μ U) ≤ L*(1/Real.sqrt N) := by
    rw [hval]
    exact (hx.first.weighted hc).trans_eq (by unfold L;ring)
  have hj' : amount μ U s ≤ L*duoScale N σ := by
    rw [amount,hm]
    exact (hx.first'.weighted hc).trans_eq (by unfold L;ring)
  have hc' := (hh.thermal_mean hv hc.positive hc.small hj hj').2
  exact fun _ hk => thermal hb hc' (symbol_budget hn hs hl ht).marked hc.positive hk

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

