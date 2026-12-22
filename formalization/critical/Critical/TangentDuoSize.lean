import Critical.TangentDuoNear
import Critical.TangentDuoRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}


open Board

theorem terminal_size (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh : 100 ≤ m.H) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀)
      {H : ℝ}, 0 ≤ H → ‖x.2.1‖ ≤ 1 →
      ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H →
      ∀ k, b.EarlierSize k X v (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X)
        H (2*historyExponent m+60) := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m,
    Board.terminal_jet W φ m B hp hh,annularGain_large 64,
    eventually_ge_atTop (4*φ.radius)]
    with A hc hjet hg hφ
  intro s x h θ D₀ b H hH h₁ X v hv ha k
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  let L := Real.exp ((2*historyExponent m+60)*A)*H
  let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
  have hb : ‖v‖ ≤ L :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [historyExponent_nonneg m]) s.pos.le)) hH)
  refine ⟨hb,?_⟩
  intro l hl'
  let U := (b.terminalMotion k X).response l
  have hM := hjet h b.room (by change A/2 ≤ -(-A);linarith only [s.pos]) h₁ v hv l hl'
  have hU : Capped (ν₀) 128 (fun z => a • U z) L :=
    b.terminal_scaled k X hl' (hc h heps _ _ hl') hg ha
  have hcost : Capped (ν₀) 128 (h.correctedJet U a l v)
      (2*Real.exp ((2*historyExponent m+60)*A)*H) := by
    obtain ⟨Y,hY,hy⟩ := hM
    obtain ⟨Z,hZ,hz⟩ := hU
    refine ⟨_,(hY.add hZ (by decide)).mono (by change L+L ≤ _; unfold L; exact le_of_eq (by ring)),?_⟩
    filter_upwards [hy,hz] with z hY hZ
    have he (T : UnitTorusOperator) : (a:ℂ) • T = a • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    change ‖h.tangentJet l z v‖ ≤ Y z at hY
    change ‖a • U z‖ ≤ Z z at hZ
    simp only [Room.correctedJet,he]
    exact (norm_sub_le _ _).trans (add_le_add hY hZ)
  rw [←mul_assoc 2]
  exact hcost
end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
