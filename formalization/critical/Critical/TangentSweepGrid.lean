import Critical.TangentSweepChecked
import Critical.MeterTrialLines

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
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
open Tangent.Match
open Alarm.Selection

open TwoLoop.Return.Difference


open Alarm.OffBall Room Slice

theorem SensorSetup.sweep_grid {u : ℝ} (hset : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m) (hnorm : Collar.normalized m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β/2)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hhalf : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M))
    (hquarter : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half.half B M))
    (hscreen : Screens W φ m 2 B (crudePrice m+13))
    {H : ℝ}
    (h₁ : HeatSource W φ m B H) (h₂ : HeatSource W φ m.half B H)
    (h₃ : HeatSource W φ m.half.half B H)
    (hc₁ : Clipping W φ (64*(sweepDepth m).val) B)
    (hc₂ : Clipping W φ (64*(sweepDepth m.half).val) B)
    (hc₃ : Clipping W φ (64*(sweepDepth m.half.half).val) B)
    (hlines : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop,
      ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ᶠ M in atTop,
      ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧ ∀ n r : ℕ, ∀ᶠ N in atTop,
        TrialLines W φ m B J R N C θ M n r c F) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop,
    ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ᶠ M in atTop,
    ∃ c F : ℝ, 0 < c ∧ 0 ≤ F ∧ ∀ n r : ℕ, ∀ K₀ K₁ K₂ : ℝ, ∀ᶠ N in atTop,
      OuterSlotTests W φ m B J R N C θ M hβ n r c F K₀ K₁ K₂ := by
  have hchecked := hset.sweep_checked hcover hB family hnorm hT hh hδ hβ hgauge hhalf hquarter
    hscreen h₁ h₂ h₃ hc₁ hc₂ hc₃
  filter_upwards [hchecked,hlines] with R hc hl
  filter_upwards [hc,hl] with J hc hl
  obtain ⟨n₀,_,h₀⟩ := hc
  filter_upwards [h₀,hl] with C hc hl
  intro θ ht hθ
  let r₀ := ⌈2/θ⌉₊
  have hr₀ : 2 ≤ θ*r₀ := by rw [mul_comm];exact (div_le_iff₀ ht).mp (Nat.le_ceil _)
  filter_upwards [hc θ ht hθ,hl θ ht hθ] with M hc hl
  obtain ⟨c,F,hc',hF,hl⟩ := hl
  refine ⟨c,F,hc',hF,?_⟩
  intro n r K₀ K₁ K₂
  filter_upwards [hc c F hc' hF r₀ hr₀,hl n₀ r₀,hl n r] with N hc hl₀ hl
  intro i _ w _ hactive A he s hfloor hw _ _ hroom hy h p hg hq
  refine ⟨Set.univ,MeasurableSet.univ,?_⟩
  intro hprep
  let d := Board.create p hβ hroom hprep (show MeasurableSet (Set.univ : Set (ℕ → Ω)) from MeasurableSet.univ)
  have hgood : d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) := by
    exact (create_good_of_monotone p hβ hroom hprep MeasurableSet.univ
      (fun i hi => d.level_le le_rfl hi h)).trans (Set.inter_univ _)
  intro a b hmatch ham _ _
  have hslots := hl₀ d hactive hfloor he hw hy hgood h hg hq hmatch.small hmatch.slope ham
  refine ⟨hl d hactive hfloor he hw hy hgood h hg hq hmatch.small hmatch.slope ham,?_⟩
  intro ρ X p₀ F₀ hmean hvar hproj
  exact hc d hactive hfloor he hw hy h hg hq hmatch ham hslots ρ hmean hvar hproj

end Board
end Gauge
end Critical.Shield.Method.Vary
