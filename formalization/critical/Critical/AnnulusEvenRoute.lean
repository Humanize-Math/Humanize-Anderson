import Critical.AnnulusEvenPay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


open Shot.Backheat








theorem local_jump (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B θ M : ℝ) (hp : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {A} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 →
      ∀ {C a b : ℝ} (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
        ∀ j < p.J, let H := d.request p z.size x X j
        d.LocalPaid X j H →
        ∀ (hj : j < p.J) (u : PT), eLpNorm (d.transferJump hj X u) 128 (d.pointLaw (j+1)) ≤
          ENNReal.ofReal (reserve N H) := by
  obtain ⟨ε,hε,he⟩ := edge_square W φ q B
  obtain ⟨L,hL⟩ := eventually_atTop.1 <| he.and (Room.RawMotion.window_response W φ m B)
  filter_upwards [spent_128 W φ m B θ M 16 hp hε,eventually_ge_atTop L,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (64*(Reading.pulseCost/β))]
    with N hs ht hφ hc
  intro A s w d hl C a b h hg hq ha hb z p x X j hj H hpay hj' u
  have hr : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  obtain ⟨he₁,he₂⟩ := hL A (ht.trans d.fit.low)
  have ho := he₂ _ d.room hr (d.motion hj' X)
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) p hz x X hj.le
  have hn : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h hg hq ha hb d.fit.low).2.2
  have hi := d.level_open (show j+1 ≤ Tangent.Radii.count N A θ from hj')
  exact d.jump_paid hj' h ho hh (d.trial_request h hg hq ha hb x hj.le)
    (hc.trans d.fit.low) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg A))))
    (hs d hl hn X hj') (he₁ d _ hi) hpay u

end Board
end Gauge
end Critical.Shield.Method.Vary
