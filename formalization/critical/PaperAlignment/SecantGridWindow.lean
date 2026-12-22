import Critical.TransitBoardSurvey

import Critical.TransitBoardSpeed

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantGridWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}

open Tangent.Radii Tangent.Cylindrical.Local.Lattice

variable {θ S U V : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}

structure SecantGridWindow (β C V θ S L : ℝ) : Prop where
  price : 100*C*V ≤ L^(1/4:ℝ)
  regime : Regime C L θ
  mesh : Nonempty (FlatGrid L β θ)
  ready : ∀ p : FlatGrid L β θ, Prepared p.cells (annulus L θ) L (Tangent.Radii.window L S)
  small : ∀ {g : ℝ}, 0 < g → g^2*L ≤ 64 → Reading.charge*g ≤ L^(-1/8:ℝ)/2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem secant_grid_windows (hp : 0 < β) (hu : β ≤ 1/100000000)
    (hc : 1 ≤ C) (V : ℝ) (hθ : 0 < θ) (hs : θ ≤ 1/5000) (hS : 0 < S) :
    ∀ᶠ N in atTop, ∀ L ≥ N, SecantGridWindow β C V θ S L := by
  apply eventually_atTop.2
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (show ∀ᶠ L in atTop, SecantGridWindow β C V θ S L from by
    filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually
        (eventually_ge_atTop (100*C*V))),
      regime (zero_le_one.trans hc) hθ hs,
      Tangent.Radii.fits hθ (by linarith only [hs]),
      flat_grid hp hu,FlatGrid.prepared hp hθ hS,Board.point_small]
      with L hv hr hfit hgrid hprep hsmall
    have hl := zero_lt_one.trans_le hr.ready.large
    exact ⟨hv,hr,hgrid (hfit le_rfl (by linarith only [hl])),hprep,
      fun hg hq => hsmall (hr.weak hg hq)⟩)
  exact ⟨L₀,fun _ hn L hL => h₀ L (hn.trans hL)⟩

end Gauge
end Critical.Shield.Method.Vary
