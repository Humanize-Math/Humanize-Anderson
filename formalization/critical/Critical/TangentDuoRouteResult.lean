import Critical.TangentDuoRouteJump
import Critical.TangentDuoRouteTerm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoRouteBalanceFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The physical return and the two changes at each new radius.
On the prefix the insertion is already paid by the sensor survey. -/
structure ReturnedSamples (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (e : State) (σ : ℝ) : Prop where
  free : let X := readingVelocity (r₀) x.2.1 e
         ∀ i, ∀ h : i < (endIndex), ∀ z, eLpNorm (d.moved h X z) 128 (d.pointLaw (i+1)) ≤
           ENNReal.ofReal (d.propagationCost X i x.2.1 + reserve N (duoScale N σ))
  green : let X := readingVelocity (r₀) x.2.1 e
          ∀ i, ∀ h : i < (endIndex), ∀ z, eLpNorm (d.transferError h X z) 128 (d.pointLaw (i+1)) ≤
            ENNReal.ofReal (reserve N (duoScale N σ))
  tail : let X := readingVelocity (s₀) x.2.1 e
         ∀ i < p.grid.part.count, p.ReturnBounds i X x.2.1 (duoScale N σ)

theorem SensorSetup.fluctuate {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ C f d₀ : ℝ, 1 ≤ C → Reading.charge ≤ C → 0 < f → f ≤ β/32 →
    ∀ C₀ K₀ H : ℝ, 0 ≤ C₀ →
    ∀ᶠ N in atTop, ∀ {A D₀ σ u₀ r v : ℝ} {s : Gauge W φ m B A}
      {b : ℝ → State} {L : Coordinates.Kinetic}
      (d : Board s (-A,b r,0) N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
      d.DecisionSignals → d.SensorLine →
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
      d.ActualRows p e σ C₀ K₀ H → d.ReturnedSamples p e σ → d.Fluctuations p e σ := by
  have hjump := h.flat_jump hcover hsc hB family hnorm hT hh hδ hβ hg hd
  filter_upwards [hjump] with R hjump
  filter_upwards [hjump,eventually_ge_atTop (0:ℝ)] with J hjump hJ
  intro θ M hθ hθ' C f d₀ hC hc₀ hpf hfc C₀ K₀ H hC₀
  have hu : θ ≤ 1/5000 := by linarith only [hθ']
  have htu : 8*f < 3*β/4 := by linarith only [hfc,q.beta]
  obtain ⟨T,hT'⟩ := eventually_atTop.1
    (warm_switch_laws W φ m B d₀ (by linarith only [hβ] : β ≤ 1)
      family.profiles hpf htu)
  filter_upwards [hjump θ M hθ,eventually_ge_atTop T,
    pair_thresholds hC hθ hu q.beta C₀ K₀ H J R,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).eventually
      (eventually_ge_atTop (100*C*(1+2*q.setup.loss.K))),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (100*C*(4*(1+C₀)))),
    RouteBalance.eventually hθ (markPrice H),
    RouteBalance.eventually hθ (endPrice K₀ (markPrice H))]
    with N hjump hN hthr hb hc ht ht'
  intro A D₀ σ u₀ r v s b L d p hsig hline hpath hi hx fr hs hL hmass hsl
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
  have t := hthr A d.fit.low
  have hscale : N^(1/50:ℝ)*σ ≤ duoScale N σ := by
    unfold duoScale Tangent.Origin.root
    have hn := d.fit.positive.le
    rw [←Real.rpow_mul_natCast (zero_le_one.trans hn)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hs.le
  have hin := hjump d hsig hline (plate_grow hJ hx) t.first hg' hq
    (L:=L) (v:=v) hs hmass hL hsl (fun i hii => (hearly i hii).trans hscale) hroll
  refine PostedFluctuations.center d p hpath t hi hx fr hs hL hmass hsl hC hb
    (hT' A (hN.trans d.fit.low)) hprob hc₀ hC₀ hc hθ.le hu hrow ⟨?_,?_⟩
  · intro _ i h
    exact posted_from_route d ht t.first hθ.le hu hg' hband.1 hs h (hearly i (Nat.le_of_lt h))
      (hrow.scalar₁ i (Nat.le_of_lt h)) ⟨fun h => hreturn.free i h,fun h => hreturn.green i h,hin i⟩
  intro _ i h
  exact p.posted_from_terminal ht' hθ.le hu d.fit.low d.fit.high hg' hband.1 hs
    (hlate i h.le) (hrow.scalar₂ i h) (hreturn.tail i h)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

