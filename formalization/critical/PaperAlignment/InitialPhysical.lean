import PaperAlignment.InitialDirections
import Critical.AnnulusHeatEvent
import Critical.AnnulusPrepared

/-! No fitted mesh, initial charges or initial data are assumed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initPhysFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

namespace Gauge
open TwoLoop.Return.Difference

open Tangent.Origin


def InitialOnStrips (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ C in atTop, ∀ᶠ Λ in atTop,
  ∀ θ ∈ Ioc (0:ℝ) (1/5000), ∀ M > 0, ∀ ε > 0, ∀ᶠ N in atTop,
  ∀ A ∈ Icc N (2*N), ∀ (s : Gauge W φ m B A) (w : Input), w ∈ Plate β J A →
    (∀ᶠ u in 𝓝 w, s.Room u) → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    Nonempty (Board s w N θ M) ∧ ∀ d : Board s w N θ M, d.initialDirections C Λ ε

theorem initial_on_strips (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hm : m.Profiles)
    (B : ℝ) (hu : β ≤ 1/100000000)
    (hs : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, StrongSafe W φ m B J R N) :
    InitialOnStrips W φ m B := by
  filter_upwards [hs] with R hs
  filter_upwards [hs] with J hs
  filter_upwards [initial_directions W φ m hm B J R hu hs,
    eventually_ge_atTop (0:ℝ)] with C hC hc
  filter_upwards [hC] with Λ hΛ
  intro θ hθ M hM ε hε
  have ht : θ ≤ 1 := by linarith only [hθ.2]
  filter_upwards [hΛ ε hε,regime hc hθ.1 hθ.2,Tangent.Radii.fits hθ.1 ht,
    Tangent.Radii.prepared hθ.1 hM] with N hf hr hfit hg
  intro A hA s w hp hw hy
  have p := hfit hA.1 hA.2
  exact ⟨⟨Board.create p hu hw (fun {_} hk => hg p hk) MeasurableSet.univ⟩,
    fun d => hf d hp hy hr⟩

end Gauge
end Critical.Shield.Method.Vary
