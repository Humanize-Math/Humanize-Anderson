import Critical.TransitArcGreenPaired
import Critical.TangentDuoRouteResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenRoutesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal


open Cubic.Feed (duoScale)

/-- The remaining two bounds after the transfer estimate. -/
structure PairedSamples (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (e : State) (σ : ℝ) : Prop where
  free : let X := readingVelocity (r₀) x.2.1 e
         ∀ i, ∀ h : i < (endIndex), ∀ z, eLpNorm (d.moved h X z) 128 (d.pointLaw (i+1)) ≤
           ENNReal.ofReal (d.propagationCost X i x.2.1 + reserve N (duoScale N σ))
  tail : let X := readingVelocity (s₀) x.2.1 e
         ∀ i < p.grid.part.count, p.ReturnBounds i X x.2.1 (duoScale N σ)

theorem SensorSetup.fluctuate_paired {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 → ∀ᶠ M in atTop,
    ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ β/32 →
    ∀ C₀ K₀ H : ℝ, 0 ≤ C₀ →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      PathInputs W φ m B J R f d₀ N A hβ →
      MeanPath.Interior (s.sample (b r)) P R u₀ → Trajectory.Body.Safe β J A (b r) →
      s.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed A N J σ b r →
      |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let ρ₀ := Tangent.Radii.radius N A θ 0
      let X := readingVelocity ρ₀ (b r).2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1 e
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ N^(1/50:ℝ)*σ) →
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ N^(1/50:ℝ)*σ) →
      d.room.self_of_nhds.PathProbes e ρ₀ N σ f d₀ →
      d.ActualRows p e σ C₀ K₀ H → d.PairedSamples p e σ → d.Fluctuations p e σ := by
  have hb := h.fluctuate hcover hsc hB family hnorm hT hh hδ hβ hg (sensor_jets W φ m B)
  have hc := h.transfer_paired hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [hb,hc] with R hb hc
  filter_upwards [hb,hc,eventually_ge_atTop (0:ℝ)] with J hb hc hJ
  intro θ hθ hθ'
  filter_upwards [hc θ hθ hθ'] with M hc
  intro C f d₀ hC hc₀ hpf hfc C₀ K₀ H hC₀
  have hu : θ ≤ 1/5000 := hθ'.trans (by norm_num)
  filter_upwards [hb θ M hθ hθ' C f d₀ hC hc₀ hpf hfc C₀ K₀ H hC₀,hc,
    Tangent.Radii.regime (le_refl 0) hθ hu] with N hb hc hr
  intro A D₀ σ u₀ r v s b L d p hpath hi hx fr hs hL hmass hsl
    e ρ₀ X Y hearly hlate hprob hrow hreturn
  have hband := coupling_band d.fit hx
  have hg' := (hpath.scalar hi hx fr d.fit).positive
  have hq : (b r).2.1^2 * N ≤ 64 := (mul_comm _ _).le.trans hband.2
  have hcut : -A/100 < -β*A := by
    linarith only [s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hroll : Through (s.rolling A (b r)) P (-A/100) (2*R) := by
    apply (s.through s (b r) le_rfl rfl hcut).mpr
    intro i hi' t ht₀ _
    have h₀ := hi.bound i hi' t ht₀
    linarith only [h₀,abs_nonneg (heightAt (s.sample (b r)) P i t)]
  have hline : d.SensorLine :=
    ⟨fun _ h' => d.room.self_of_nhds.rate_sensor h',
      fun l h' => d.room.self_of_nhds.contact_sensor h'.le (s.grid.arc_right l)⟩
  exact hb d p d.sensor_signals hline hpath hi hx fr (v:=v) (L:=L) hs hL hmass hsl
    hearly hlate hprob hrow ⟨hreturn.free,
      hc d (plate_grow hJ hx) hr hg' hq (v:=v) (L:=L) hs hmass hL hsl hearly hroll,
      hreturn.tail⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
