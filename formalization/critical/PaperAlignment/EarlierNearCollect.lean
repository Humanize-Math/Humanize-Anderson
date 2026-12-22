import PaperAlignment.EarlierNearClose
import PaperAlignment.EarlierNearDiscard

/-! Charge a whole consecutive sum of moving labels. The remainder is paid once. -/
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

private theorem earlier_interval_cap {α : Type} [MeasurableSpace α] {ρ : Measure α}
    (S : Finset ℕ) {V : ℕ → α → ℂ} {B : ℕ → ℝ}
    (h : ∀ j ∈ S, Capped ρ 128 (V j) (B j)) :
    Capped ρ 128 (fun z => ∑ j ∈ S, V j z) (∑ j ∈ S, B j) := by
  classical
  unfold Capped at h
  choose! f hf hmaj using h
  refine ⟨_,Bound.sum (C:=B) (T:=f) (by decide) S hf,?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hmaj] with z hz
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hz)

def MotionInterval (i k : ℕ) (X : TangentV) (H κ γ K₀ : ℝ) :=
  let S := (h₀).safe (obs)
  ∀ u : PT,
    Capped ((ν₀).restrict S) 128 (d.annularEntry e i k X u)
      (Real.exp (-κ*(dist u.1 u.2/obsR)) *
        (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 1) + Real.exp (-K₀*A)*H) ∧
    ∀ m₀ R : ℝ, 4 ≤ m₀ → 4*(φ.radius+m.d.φ.radius) ≤ m₀ → m₀*obsR ≤ R →
      (∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) →
      Capped ((twins W (testing R u.1)).restrict (S ×ˢ S)) 128
        (fun z => d.annularEntry e i k X u z.1 - d.annularEntry e i k X u z.2)
        (2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*
          (∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ 2)) + Real.exp (-K₀*A)*H)

theorem earlier_interval (hk : k ≤ endIndex)
    (hK : 6*(K₀+2) ≤ historyExponent m) (hE : MeasurableSet E)
    (hp : (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hc : d.MotionBounds e ((h₀).safe (obs) ∩ Eᶜ) κ γ K₀)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
    (hs : ∀ j ∈ Finset.Ico i k, rad j ≤ obsR)
    (hZ : ∀ u : PT, Capped ν₀ 256 (d.annularEntry e i k X u)
      (2*(Real.exp ((historyExponent m+56)*A)*H))) :
    d.MotionInterval e i k X H κ γ K₀ := by
  let S := (h₀).safe (obs)
  intro u
  have hA : 1 ≤ A := by linarith only [s.large]
  have hH := (norm_nonneg _).trans hX
  have hS : MeasurableSet S := (h₀).safe_meas e.bound
  have hh (j) (hj : j ∈ Finset.Ico i k) := hc X hX j
    ((Finset.mem_Ico.mp hj).2.trans_le hk) (hs j hj) u
  constructor
  · apply earlier_motion_discard hA hH hK hE hS hp (hZ u)
    rw [Finset.mul_sum]
    exact earlier_interval_cap (Finset.Ico i k) (V:=fun j => d.motionReport e j X u)
      (fun j hj => (hh j hj).1)
  intro m₀ R hm hφ hr hn
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  apply earlier_motion_discard_twin hA hH hK hE hS hp (hZ u)
    (Twin.first ν₀ hU) (Twin.second ν₀ hU)
  rw [Finset.mul_sum,Finset.mul_sum]
  have hz := earlier_interval_cap (Finset.Ico i k)
    (V:=fun j (z : (ℕ → Ω) × (ℕ → Ω)) => d.motionReport e j X u z.1 - d.motionReport e j X u z.2)
    (B:=fun j => 2*(Real.exp (-(motionGap γ K₀ A (m₀/2)/2))*d.motionHeight X H j (obsR) κ 2))
    (fun j hj => (hh j hj).2 m₀ R hm hφ hr (hn j hj))
  exact hz.major (.of_forall fun z => by rw [Finset.sum_sub_distrib]; exact le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary