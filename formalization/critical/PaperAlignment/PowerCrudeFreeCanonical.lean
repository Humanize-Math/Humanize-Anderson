import PaperAlignment.PowerCrudeFreeReduction
import PaperAlignment.PowerCrudeFreeGrid
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCanonicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

/-- Actual centered free transport of a velocity, including the preceding
annular motions. The choice of the grid and the good event precedes the
choice of velocities. -/
theorem T_onemotion_free_grid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β J A x →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∃ d : Board s (-A,x,0) N θ M,
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
      ∀ {b : ℝ → State} {t v σ : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b t → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b t v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := N^(1/50:ℝ)*σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      ∀ i, ∀ hi : i < Tangent.Radii.count N A θ, ∀ z, Bound ν₀ 128 (d.freeCentered hi X z)
        (2*(d.propagationCost X i x.2.1 + reserve N (duoScale N σ) +
          Real.exp (-2*A)*duoScale N σ)) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hg hcover hw hb
  obtain ⟨d⟩ := Alarm.Direct.exists_list
  obtain ⟨i,hr,hcal,_⟩ := ((hcover d).and (Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb d)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B d i
  have hh : 103 < m.H := by unfold m; rw [hcal.score]; norm_num
  have hδ : q.δ ≤ β := hcal.gap.le
  obtain ⟨b⟩ := hcal.family
  have hg' := hg d i
  have hw' := hw q m hcal.step
  refine ⟨q,m,hw',?_⟩
  filter_upwards [hg'.front_unscaled hr hcal.screens hb b hcal.basis.normalized hT hh hδ p.tiny hw'] with R hf
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with J hf hJ
  intro θ hθ ht
  filter_upwards [hf θ hθ ht,eventually_gt_atTop (0:ℝ)] with M hf hM
  filter_upwards [hf,free_board_exists W φ m B p.tiny hJ hθ (ht.trans (by norm_num)) hM] with N hf hu
  intro A x s ha ha' hx hS
  obtain ⟨d,hgood⟩ := hu (s:=s) ha ha' hx
  refine ⟨d,hgood,?_⟩
  intro b t v σ L hσ hm hL hv e X H hd
  exact hf d hgood (plate_grow hJ.le hx) (v:=v) (L:=L) hσ hm hL hv hd hS

end Board
end Gauge
end Critical.Shield.Method.Vary
end
