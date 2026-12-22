import Critical.TangentDuoUniform
import Critical.TangentDuoZero
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoProbesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Origin
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)

/-- Both observations at an insertion use the same noise shift.
A zero physical velocity is handled with the null shift. -/
theorem flat_probes (hr : Regime C N θ) (ht : θ ≤ η₁) (hg : 0 < x.2.1)
    (hF : 1 ≤ F) (hσ : 0 ≤ σ) {b : ℝ}
    (hv : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*A)*σ)
    (hH : Cubic.Warm.reach N * duoScale N σ ≤ 2*(σ*Real.exp (b*A)))
    (hall : ∀ j, ∀ hj : j < endIndex,
      d.DirectionMoments (readingVelocity (r₀) x.2.1 e) hj x.2.1 (duoScale N σ) c F) :
    (∀ l ∈ Set.Icc (indices 0) (s.grid.firstFace (-A/100)), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l), y ∈ Set.Icc (rtime 0) (-A/100) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ c F) ∧
    ∀ l ∈ Set.Ico (indices 0) (s.grid.firstFace (-A/100)), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ b 0 := by
  have he := Gauge.reading_forward (d.fit.pos (Nat.zero_le _)) hg e
  have he' : Real.log (rad endIndex) = -A/100 := by
    rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp]
  rw [← he']
  by_cases hu : e = 0
  · constructor
    · intro l hl hl' t hy h
      obtain ⟨j,hj,hsub,hsub'⟩ := d.probe_cover hl hy h
      exact d.direction_probe hj (hall j hj) d.fit.positive.le ht le_rfl le_rfl
        (zero_le_one.trans hF) le_rfl he hsub hl' hy hsub'
    · intro l _ hl
      subst e
      exact d.flat_zero hl hσ _ _
  exact d.early_probes hr ht le_rfl le_rfl (zero_le_one.trans hF) he
    (d.flat_factor hg hu hσ hv) (fun i hi => ⟨_,le_rfl,hH,hall i hi⟩)

theorem flat_growth {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A σ : ℝ}, N ≤ A → 0 ≤ σ →
      Cubic.Warm.reach N * duoScale N σ ≤ 2*(σ*Real.exp (b*A)) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(11:ℕ)) b hb
  filter_upwards [h.eventually (ge_mem_nhds (show (0:ℝ) < 2 by norm_num)),
    eventually_ge_atTop (1:ℝ)] with N hu hn
  intro A σ hA hσ
  have hr : root N ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/100:ℝ) ≤ 1)
  have hc : Cubic.Warm.reach N ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/40000000:ℝ) ≤ 1)
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at hu
  have h' : Cubic.Warm.reach N * root N ^ 10 ≤ 2*Real.exp (b*A) :=
    calc
      _ ≤ N * N^10 := mul_le_mul hc (pow_le_pow_left₀ (by unfold root;positivity) hr _)
        (by positivity) (by linarith only [hn])
      _ = N^11 := by ring
      _ ≤ 2*Real.exp (b*N) := hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hA hb.le)) (by norm_num)
  exact (le_of_eq (by unfold duoScale; ring : Cubic.Warm.reach N * duoScale N σ =
    Cubic.Warm.reach N * root N^10 * σ)).trans
      ((mul_le_mul_of_nonneg_right h' hσ).trans_eq (by ring))

/-- Joint compensated heat estimates before the final test, for a
mass, coupling and matrix direction with a common bound across all slabs. -/
theorem compensated (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (hnorm : Collar.normalized m) (K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000000000 →
    ∀ M : ℝ, ∃ F : ℝ, 1 ≤ F ∧ ∀ J C b₀ : ℝ, 0 ≤ J → 1 ≤ C → 0 < b₀ →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → (-A,x,0) ∈ Plate β J A → d.SafeCost → d.Certified → d.Pulses →
      Regime C N θ → 0 < x.2.1 → ‖x.2.1‖ ≤ 1 →
      (∀ i ≤ Tangent.Radii.count N A θ, d.PulseSlope i (frozenExponent q m.H K)) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      (∀ j, ∀ hj : j+1 < Tangent.Radii.count N A θ, d.RoughStrip X hj H) →
      (∀ l ∈ Set.Icc (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-A/100)), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l),
          y ∈ Set.Icc (Real.log (Tangent.Radii.radius N A θ 0)) (-A/100) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ c F) ∧
      ∀ l ∈ Set.Ico (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-A/100)), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ b₀ 0 := by
  obtain ⟨c,hc,hu⟩ := flat_uniform W φ m hB hp hnorm K hloc hh hd hβ
  refine ⟨c,hc,?_⟩
  intro θ hθ ht M
  obtain ⟨F,hF,hpass⟩ := hu hθ ht M
  refine ⟨F,hF,?_⟩
  intro J C b₀ hJ hC hb
  filter_upwards [hpass J C hC,flat_growth hb,
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hu' h₁ h₂
  intro A σ x s d hsig hP hs hc hp hr hg hw hsl b r v L hσ hm hL hl e X H hD hR
  obtain ⟨hH,hv,hx⟩ := d.compensate_arc hσ hm hL hl hJ h₂
  have hh' : d.FlatScale X H := d.flat_velocity hg (hσ.le.trans hH) (hv.trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH hσ.le
      (Real.exp_pos _).le)) hx hD
  have h := hu' d hsig hP hs hc hp hr hw hh' hx hsl hR
  exact d.flat_probes hr (by linarith only [ht]) hg hF hσ.le hv
    (h₁ d.fit.low hσ.le) h

end Board
end Gauge
end Critical.Shield.Method.Vary
