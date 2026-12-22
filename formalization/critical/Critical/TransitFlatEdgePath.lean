import Critical.TransitFlatEdgeDelta
import Critical.TransitLevelFree
import Critical.TransitLevelVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatDeltaPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
theorem LevelPath.jump_from_differences {R₀ : ℝ}
    (path : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (pt : g.LevelPoint w y f t)
    (hf : g.FreeLevel (levelState j w y f t))
    (h : g.Room (levelInput j w y f t))
    (hj : i < g.grid.k) (he : g.grid.logPoint (i+1) = (t₀)) (hv : 0 ≤ V)
    (hn : 1 ≤ (A₀)) (ha : 1 + Real.log (8*(2+1+B+1))/2 ≤ (β/2)*(A₀)/20)
    (h₁ : 2*Real.exp (-(β/2)*(A₀)) ≤ Real.exp (-(β/2/4)*(A₀))^2)
    (h₂ : q.half.setup.M * (9*Real.exp (-(β/2/4)*(A₀))*Real.exp ((β/2/8)*(A₀))) ≤ 1)
    (hr : 10*R ≤ R₀) (hm : Reset.Available W φ m.half B J R₀ (A₀))
    (hb : Room.EdgeFourth W φ m.half B (A₀))
    (hc : ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝[>] t,
      h.EdgeDelta hj he (levelState j w y f s) ((s-t)*(V+ε))) :
    RightSlope (fun s => g.jumpAt i (levelState j w y f s)) t V := by
  have ht' := Ioo_subset_Icc_self ht
  refine Room.edge_slope (X:=levelState j w y f) h hj he hv (path.level t ht')
    (path.safe t ht') hn ha h₁ h₂ ?_
  intro ε hp
  have hw : ∀ᶠ s in 𝓝[>] t, g.Room (levelInput j w y f s) :=
    (pt.velocity.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hf.around
  have hw' : ∀ᶠ s in 𝓝[>] t, s ∈ Icc (0:ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  filter_upwards [hc ε hp,hw,hw'] with s hs h' hi
  exact hs.tests h' (path.level t ht') (path.safe t ht') (path.level s hi)
    (path.safe s hi) (by linarith only [hr]) hm hb

end Gauge
end Critical.Shield.Method.Vary
