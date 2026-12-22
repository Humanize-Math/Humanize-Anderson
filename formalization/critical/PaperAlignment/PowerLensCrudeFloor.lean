import PaperAlignment.PowerLensCrudePhysical

/-! The prices and the threshold distance are measured in the integer index of the strip. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensCrudeFloor : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

def ShortTailInteger (d : Board s w N θ M) (X : TangentV) (p : ℝ) (H γ c : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j), t ≤ -Critical.Budget.a*A →
    (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
    ∀ (x : PT) (u : ℝ), 64*N^2 ≤ u →
      (u*Real.exp t ≤ dist x.1 x.2 →
        BoundUpTo ν₀ (2*p) (d.shortRowEntry hσ hk X hj ht x) (Real.exp (c*N-γ*u)*H)) ∧
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[sourceInfo W j x.1 (u*Real.exp t)] Y ∧
        BoundUpTo ν₀ (2*p) (fun z => d.shortRowEntry hσ hk X hj ht x z - Y z)
          (Real.exp (c*N-γ*u)*H)

theorem crude_floor_price {p γ c : ℝ} (hc : 0 < c)
    (hp : d.ShortPointOrders hσ X p (Real.exp (c*A)*H))
    (hm : d.AllCellOrders X p (Real.exp (c*A)*H))
    (ht : d.ShortTailOrders hσ X p H γ c) :
    d.ShortPointOrders hσ X p (Real.exp ((2*c)*N)*H) ∧
    d.AllCellOrders X p (Real.exp ((2*c)*N)*H) ∧ d.ShortTailInteger hσ X p H γ (2*c) := by
  have hN : A ≤ 2*N := d.fit.high
  have hn₀ : 0 ≤ H := by
    have hz := (hp (Nat.zero_le _) (Nat.zero_le _) (s.grid.arc_left 0)).1.1
    exact nonneg_of_mul_nonneg_right hz (Real.exp_pos _)
  have he : c*A ≤ 2*c*N := by linarith only [mul_le_mul_of_nonneg_left hN hc.le]
  have hu : Real.exp (c*A)*H ≤ Real.exp (2*c*N)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hn₀
  refine ⟨?_,?_,?_⟩
  · intro k hk j hj t h
    exact ⟨lens_bound_mono (hp hk hj h).1 hu,fun z =>
      lens_bound_mono ((hp hk hj h).2 z) hu⟩
  · intro i hi r y j
    exact lens_bound_mono (hm hi y j) hu
  intro k hk j hj t h hy hi z u hv
  have hu' : 16*A^2 ≤ u := by nlinarith only [hv,pow_le_pow_left₀ s.pos.le hN 2]
  obtain ⟨hs,Y,hY,hl⟩ := ht hk hj h hy hi z u hu'
  have hu'' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub_right he (γ*u))) hn₀
  exact ⟨fun h => lens_bound_mono (hs h) hu'',Y,hY,lens_bound_mono hl hu''⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
