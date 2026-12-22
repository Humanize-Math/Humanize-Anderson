import PaperAlignment.EarlierNearReadings
import PaperAlignment.EarlierNearAll

/-! The near-motion part of T:supp with one measurable local approximation on the raw inputs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection


variable {K₀ : ℝ}

theorem SensorSetup.earlier_motions_localized {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hK : 0 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ γ ≤ κ ∧ ∀ᶠ N in atTop, 4*(16*|M|+2) ≤ N^(θ/2) ∧
    ∀ {A C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      Regime C N θ → (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
      ∀ {i k : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ →
        (∀ j ∈ Finset.Ico i k, Tangent.Radii.radius N A θ j ≤ Real.exp y) →
        d.MotionReadings e i k X H κ γ K₀ := by
  filter_upwards [SensorSetup.earlier_unified g hsc hB family hT hh hδ hβ hgauge hK hK'] with R hp
  filter_upwards [hp] with J hp
  intro θ hθ M
  obtain ⟨κ,γ,hκ,hγ,hγ',hp⟩ := hp hθ M
  refine ⟨κ,γ,hκ,hγ,hγ',?_⟩
  filter_upwards [hp,earlier_motion_256 W φ m B hh,eventually_ge_atTop (64:ℝ),
    (tendsto_rpow_atTop (half_pos hθ)).eventually (eventually_ge_atTop (4*(16*|M|+2))),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually
      (eventually_ge_atTop (2*φ.radius))] with N hp hc hN hcost hN'
  refine ⟨hcost,?_⟩
  intro A C x s d h hw hx hq hrun y e hy hi hs X H hX i k h₁ h₂ hr
  obtain ⟨E,hE,hE',ha,hb,hc'⟩ := hp.2 d hw hx hq hrun e hy hi (d.earlier_initial_padding hw hN' hs)
  have he : s.grid.firstFace y < s.grid.k := by
    by_contra! hle
    have hu := s.grid.logPoint_mono hle
    rw [show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at hu
    exact (not_le_of_gt (MarkSite.ofShot hB e hy).before) hu
  have hu : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  have ha' : A/2 ≤ -(-A,x,(0:State)).1 := by
    change A/2 ≤ - -A
    linarith only [s.pos]
  have hw' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hx]
  exact d.earlier_motion_readings e hu hκ hx hγ hγ' (by linarith only [hN]) hw he h hθ hp.1 hE hE' ha hb
    (fun X {_} hX {_} hj {_} hr => hc' X hX hj hr) hX hK' hs h₁ h₂ hr (hc d ha' hs₀ X hX h₁ h₂ e)

#print axioms SensorSetup.earlier_motions_localized
end Board
end Gauge
end Critical.Shield.Method.Vary