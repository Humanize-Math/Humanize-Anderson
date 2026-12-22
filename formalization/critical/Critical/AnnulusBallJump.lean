import Critical.AnnulusBallStages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

open Alarm.OffBall

theorem stage_jump (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∃ c > (0:ℝ), ∀ u : ℝ, 0 ≤ u →
      Clipping W φ (256*(c+11)+10) B → Clipping W φ (256*((u+1)+2)) B →
      PreparedAt W φ m B (c+26) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ (r f : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        d.Stages hj X r f n u H →
        ∀ y : PT, eLpNorm (d.transferJump hj X y) 128 (d.pointLaw (j+1)) ≤
          ENNReal.ofReal (reserve N (H + driftSource A (1/50) X)) := by
  obtain ⟨c,hc,he⟩ := trial_moment W φ m B family.profiles (by decide : 0 < 128)
  refine ⟨c,hc,?_⟩
  intro u hu h₁ h₂ hw
  filter_upwards [middle_sensor W φ m hB family hc.le hu h₁ h₂ hT hh hδ hβ hg hw,
    step_statistics W φ m hB family hc.le hu h₁ h₂ hT hh hδ hβ hg] with R h₃ h₄
  filter_upwards [h₃,h₄] with J h₅ h₆
  obtain ⟨n,hn,h₅⟩ := h₅
  obtain ⟨_,_,_,_,h₆⟩ := h₆
  refine ⟨n,hn,?_⟩
  intro r f hf θ M
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((h₆ 0).and
    (origin_sensor W φ m hB family.profiles (f+2+2*(4*n))))
  filter_upwards [h₅ r f hf,he,eventually_ge_atTop L,sensor_limit W φ m B family.profiles,
    jump_extra W φ m B θ M family.profiles] with N h₇ h₈ h₉ h₁₀ h₁₁
  intro A s w d hP hS C a b h hg' hq ha hb z p x X j hj H hst y
  have hA := s.pos
  have h₁₂ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [hA]).trans hP.1
  have hM : d.Higher X 256 H c := h₈ d h₁₂ h hg' hq ha hb x hj.le
  have hy : H ≤ H + driftSource A (1/50) X :=
    le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  refine h₁₁ d h₁₂ h hg' hq ha hb x j hj hy (h₁₀ d h (d.higher_mono hM hy) ?_) hj y
  obtain ⟨hi,hj₀⟩ := hL A (h₉.trans d.fit.low)
  have hact := d.board_activation (show j+1 ≤ Tangent.Radii.count N A θ from hj)
    (hi d hP hS hj).2.2
  intro l hl
  rcases hst l hl with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact d.sensor_mono (hj₀ d hP hj hl ht hact h hg' hq ha hb x hu) hy
  exact h₇ d hP hS hj hl ht hM hu

end Board
end Gauge
end Critical.Shield.Method.Vary

