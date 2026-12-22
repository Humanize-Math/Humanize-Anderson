import PaperAlignment.PowerCrudeNormed
import PaperAlignment.PowerCrudeLocality
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcGlobalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ


def TailAt (d : Board s w N θ M) (X : TangentV) (p : ℕ) (H γ c : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j), t ≤ -Critical.Budget.a*A →
    (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
    ∀ (x : PT) (u : ℝ), 16*A^2 ≤ u →
      (u*Real.exp t ≤ dist x.1 x.2 →
        ∀ r : ℕ, r ≤ 2*p → Bound ν₀ r (d.rowEntry hk X hj ht x) (Real.exp (c*A-γ*u)*H)) ∧
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
        ∀ r : ℕ, r ≤ 2*p → Bound ν₀ r (fun z => d.rowEntry hk X hj ht x z - Y z)
          (Real.exp (c*A-γ*u)*H)

/-- Whole-law transport estimates throughout the restart window. No good-event
indicator is applied to any of the four physical norms or either tail bound. -/
theorem T_crude (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
        d.AnyRadius X (2*p) (Real.exp (c*A)*H) ∧ d.AnyRadius X p (Real.exp (c*A)*H) ∧
        d.MotionCells X (2*p) (Real.exp (c*A)*H) ∧ d.MotionCells X p (Real.exp (c*A)*H) ∧
        d.TailAt X p H γ c := by
  obtain ⟨a,ha,hm⟩ := paper_crude_moments W φ m B family hp
  obtain ⟨δ,hd,b,hb,hs⟩ := paper_crude_separation_global W φ m B family hp
  obtain ⟨ε,he,e,he',hl⟩ := paper_crude_locality_global W φ m B family hp
  let c := max a (max b e)
  let γ := min δ ε
  refine ⟨γ,lt_min hd he,c,ha.trans_le (le_max_left _ _),?_⟩
  intro M₀
  filter_upwards [hm,hs,hl M₀,eventually_ge_atTop (4:ℝ)] with N hm hs hl hn
  intro A θ M C J s w d hM g hw hv X H hf hnz
  have ha₀ : A/2 ≤ -w.1 := by linarith only [hw.1,d.fit.low,hn]
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : Real.exp (a*A)*H ≤ Real.exp (c*A)*H :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) s.pos.le)) hH
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm d ha₀ hv X hf hnz
  refine ⟨d.any_radius h₁ hc,d.any_radius h₂ hc,?_,?_,?_⟩
  · intro i hi r y j
    exact (h₃ hi y j).mono hc
  · intro i hi r y j
    exact (h₄ hi y j).mono hc
  intro k hk j hj t ht ht' hi x u hu
  have hji := d.crude_interior hj ht ht'
  have hu' : 0 ≤ u := by linarith only [hu,sq_nonneg A]
  have hex {C D : ℝ} (hC : C ≤ c) (hD : γ ≤ D) :
      Real.exp (C*A-D*u)*H ≤ Real.exp (c*A-γ*u)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right hC s.pos.le) (mul_le_mul_of_nonneg_right hD hu'))) hH
  constructor
  · intro hfar r hr
    have hh := (hs d ha₀ hv X hf hnz hk hji ht x u (by linarith only [hu,sq_nonneg A]) hfar).1
    have hsmall := hex (show b ≤ c from (le_max_left b e).trans (le_max_right _ _)) (min_le_left δ ε)
    exact ((hh.bound (d.rowEntry_measured_global hk X hj ht x)).limit hr).mono hsmall
  obtain ⟨Y,hY,hy⟩ := hl d hM g hw hv X hf hnz hk hji ht hi x u hu
  have hsmall := hex (show e ≤ c from (le_max_right b e).trans (le_max_right _ _)) (min_le_right δ ε)
  exact ⟨Y,hY,fun r hr => (hy r hr).mono hsmall⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
