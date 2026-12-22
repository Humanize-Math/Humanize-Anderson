import Critical.TangentDuoCrudeBoth
import Critical.AnnulusFreeRareLimit
import Critical.TransitArcScalarReadingAdvance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointCeilingPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)

open FreeSum


theorem SensorSetup.reading_ceiling {u : ℝ} (h : SensorSetup W φ m B K u)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop,
        ∀ {A y r v σ C₀ f d₀ : ℝ} {s : Gauge W φ m B A}
          {b : ℝ → State} {L : Coordinates.Kinetic},
          s.OrbitSite b r v y N σ J R C₀ L →
          ReadingCeiling s b L r v σ N θ M D₀ J R f d₀ hβ := by
  filter_upwards [h.crude_both hsc hB family hnorm hT hh hδ hβ hg] with R ht
  filter_upwards [ht,eventually_ge_atTop (0:ℝ)] with J ht hJ
  intro θ hθ _
  filter_upwards with M
  filter_upwards with D₀
  filter_upwards [ht hθ M D₀,eventually_ge_atTop (64:ℝ)] with N ht hN
  intro A y r v σ C₀ f d₀ s b L site d p _ _ _ _ _ _ _ hpath e r₀ X Y S _
  have hg' := (hpath.scalar site.interior site.safe site.free d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans (coupling_band d.fit site.safe).2
  have hrun : Through (s.sample (b r)) P (-β*A) (2*R) := by
    intro k hk t ht₀ _
    linarith only [site.interior.bound k hk t ht₀,abs_nonneg (heightAt (s.sample (b r)) P k t)]
  have hw : (b r).2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg (b r).2.1)]
  have hga : 1 ≤ (b r).2.1*A := by
    have hc := (coupling_band d.fit site.safe).1
    have hc' := mul_le_mul_of_nonneg_left (show (b r).2.1^2 ≤ (b r).2.1 by nlinarith only [mul_le_mul_of_nonneg_left hw hg'.le])
      (show 0 ≤ N by linarith only [hN])
    linarith only [hc,hc',mul_le_mul_of_nonneg_left d.fit.low hg'.le]
  have hP := plate_grow hJ site.safe
  have hs : 1 ≤ S := Real.one_le_rpow (by linarith only [hN]) (by norm_num)
  have hc : 0 ≤ readingLimit A*‖e‖ :=
    mul_nonneg ((Real.exp_pos A).le.trans (readingLimit_ge A)) (norm_nonneg _)
  have hx : ‖(b r).2.1‖ ≤ 1 := by rw [Real.norm_of_nonneg hg'.le]; exact hw
  obtain ⟨hl,hr⟩ := ht d p hP hg' hx hga hq hrun e
  have ha := le_mul_of_one_le_left hc hs
  exact ⟨fun i hi => (hl i hi).trans ha, fun i hi => (hr i hi).trans ha⟩

theorem SensorSetup.adaptive_windows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    {ξ : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1/100000) :
    ∀ᶠ R in atTop, Batch.AdaptiveWindows W φ m B R ξ := by
  filter_upwards [h.reading_advance hcover hwidth hsc hB family hnorm hT hh hδ hβ hg
    hξ hu₀ FreeSum.rare_volume,
    h.reading_ceiling hsc hB family hnorm hT hh hδ hβ hg] with R ha hc
  exact ha hc

end Board
end Gauge
end Critical.Shield.Method.Vary
