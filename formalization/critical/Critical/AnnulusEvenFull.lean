import Critical.AnnulusEvenSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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






theorem walk_bound (X : TangentV) {c : ℝ} (hc : 10 ≤ c)
    (ht : d.JetCap X (Real.exp (c*A))) (ha : s.Account (Real.exp (2*A)))
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (coord (endLevel+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (hm : multiplier β M N A ((β/2)^2 * Shot.speed m A) ≤
      Real.exp ((historyExponent m+35)*A))
    (hL : (Tangent.Radii.count N A θ : ℝ) ≤ A)
    (hk : k ≤ endIndex) (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ 128 (fun z =>
      (h₀).tangentJet l z (forward (r₀) w.2.1.2.1 X) - d.U hk X l z)
      (Real.exp ((c+1+(historyExponent m+35))*A^2)*‖forward (r₀) w.2.1.2.1 X‖) := by
  let v := forward (r₀) w.2.1.2.1 X
  have hp : 0 ≤ (β/2)^2 * Shot.speed m A :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hu := d.walk_128 X ht (Real.exp_pos _).le hp hg hk l hl
  dsimp only at hu
  refine ((ht l hl).sub hu (by decide)).mono ?_
  have h₁ : Real.exp (c*A)*‖v‖ ≤ initialBill s v (Real.exp (c*A)) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (kineticCost_nn s)) (norm_nonneg _)
  rw [←add_sub_assoc]
  refine (sub_le_iff_le_add.mpr ?_)
  rw [add_comm]
  exact add_le_add (bill_exp (by linarith only [hc]) (by linarith only [historyExponent_nonneg m])
    (d.fit.positive.le.trans d.fit.low) ((Nat.cast_le.mpr hk).trans hL)
    (zero_le_one.trans (multiplier_one _ _ _ _ hp)) hm (norm_nonneg v)
    (bill_price ha hc)) h₁

theorem crude_128 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B θ M : ℝ) (hp : m.Profiles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {A} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ)
        (l : ℕ), l ≤ s.grid.k →
        Even.Capped ν₀ 128 (fun z => d.room.self_of_nhds.tangentJet l z
          (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X) - d.U hk X l z)
          (Real.exp (c*A^2)*‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖) := by
  obtain ⟨c,hc,he⟩ := jet_uniform W φ m B hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and ((Gauge.account W φ m B).and
    ((multiplier_upper m M).and (Room.coord_small (W:=W) (B:=B) φ m)))
  refine ⟨c+1+(historyExponent m+35),by linarith only [hc,historyExponent_nonneg m],?_⟩
  filter_upwards [count_length θ,eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)]
    with N hn ht hφ
  intro A s w d hl hg X k hk l hℓ
  obtain ⟨hj,ha,hm,hq⟩ := hT A (ht.trans d.fit.low)
  have hr : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  exact d.walk_bound X hc (hj d hl hg X) (ha s)
    (hq _ hr _) (hm d.fit) (hn d.fit) hk l hℓ

end Board
end Gauge
end Critical.Shield.Method.Vary
