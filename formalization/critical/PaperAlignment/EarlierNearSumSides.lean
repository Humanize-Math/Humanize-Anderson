import PaperAlignment.EarlierNearSides
import PaperAlignment.EarlierNearCollect

/-! Summing the separated one-sample costs for a full interval of motions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}



private theorem earlier_interval_sides {α : Type} [MeasurableSpace α] {ρ : Measure α}
    (S : Finset ℕ) {V : ℕ → α → ℂ} {B : ℕ → ℝ} {ν : Measure (α × α)} {F : Set α}
    (h : ∀ j ∈ S, ∃ U : α → ℝ, Bound ρ 128 U (B j) ∧ ∀ᵐ z ∂ν,
       z.1 ∈ F → z.2 ∈ F → ‖V j z.1 - V j z.2‖ ≤ U z.1 + U z.2) :
    ∃ U : α → ℝ, Bound ρ 128 U (∑ j ∈ S, B j) ∧ ∀ᵐ z ∂ν,
       z.1 ∈ F → z.2 ∈ F →
       ‖(∑ j ∈ S, V j z.1) - (∑ j ∈ S, V j z.2)‖ ≤ U z.1 + U z.2 := by
  classical
  choose! f hf hmaj using h
  refine ⟨_,Bound.sum (C:=B) (T:=f) (by decide) S hf,?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hmaj] with z hz ha hb
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hz j hj ha hb)

theorem earlier_motion_sides_interval (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hγ : 0 < γ) (hγ' : γ ≤ κ) (hN : 2 ≤ N)
    (hw : w ∈ Plate β J A) (he : (obs) < s.grid.k)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^(1:ℝ)))
    (ha' : d.MotionTwin e E γ K₀)
    (hb : ∀ {j : ℕ} (hj : j < endIndex), d.MotionPaid hj X H)
    (hs : (r₀) ≤ obsR) (hk' : k ≤ endIndex) (u : PT)
    (hm : 4 ≤ m₀) (hδ : 4*(φ.radius+m.d.φ.radius) ≤ m₀)
    (hr : m₀*obsR ≤ R)
    (hn : ∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 U (Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*
        (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 2)) ∧
      ∀ᵐ z ∂twins W (testing R u.1), z.1 ∈ E → z.2 ∈ E →
        ‖d.annularEntry e i k X u z.1 - d.annularEntry e i k X u z.2‖ ≤ U z.1 + U z.2 := by
  rw [Finset.mul_sum]
  refine earlier_interval_sides (Finset.Ico i k) (V:=fun j => d.motionReport e j X u) ?_
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).2.trans_le hk'
  have ht' := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (obs) ≤ RealAxis.HeatSymbol.time (-y) at ht'
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht'
  have heq : Real.sqrt ((obsR)^2) = obsR := Real.sqrt_sq (Real.exp_pos _).le
  have h₀' := hs.trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀' ht'
  rw [heq] at h₁
  refine d.earlier_motion_pair e hj' hu hk hg hγ hγ' hN ha ha' (fun {_} h => hb hj' h) u h ht hl hm (hn j hj) ?_
  linarith only [h₁,hr,mul_le_mul_of_nonneg_right hδ (Real.exp_pos y).le]

end Board
end Gauge
end Critical.Shield.Method.Vary