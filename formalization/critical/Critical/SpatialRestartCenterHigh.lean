import Critical.SpatialRestartCenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCenterHighFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartCenterHighSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartCenterHighBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

private theorem bill_upper {r ξ Y Z c t : ℝ} (ht : 1 ≤ t) (hZ : 0 < Z)
    (hξ : ξ ≤ Real.exp (8*t)*Z) (hξ' : 0 ≤ ξ)
    (hc : 0 ≤ c) (hu : c ≤ Real.exp (5*t))
    (hY : Y ≤ Real.exp ((r+11)*t)) :
    c * (Y*ξ + Real.exp ((r+39)*t)*Z) / Z ≤ Real.exp ((r+45)*t) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h₁ : Y*ξ ≤ Real.exp ((r+39)*t)*Z := by
    refine (mul_le_mul hY hξ hξ' (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ht])) hZ.le
  rw [div_le_iff₀ hZ]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hc).trans ?_
  rw [←two_mul,←mul_assoc c]
  have h₂ : 2 ≤ Real.exp t := by linarith only [ht,Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu h₂ (by norm_num) (Real.exp_pos _).le)
    (by positivity)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
  ring_nf

theorem oldMean_high (hk : k ≤ endIndex) (X : TangentV) (hr : d.Retention)
    (hC : rowCost β M N ≤ Real.exp (5*A)) (x : UnitTorus) :
    ‖d.cubeProbe hk x (d.oldMean hk X)‖ / scaling w A (r₀) X ≤
      Real.exp ((historyExponent m+45)*A) := by
  let p := s.scheduled d.fit d.small hk
  let v := forward (r₀) w.2.1.2.1 X
  let σ := scaling w A (r₀) X
  let a := d.site hk
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have hσ : 0 < σ := Shot.factor_pos _ _ _ _
  have hx : ‖v‖ ≤ Real.exp (8*A)*σ := by
    unfold σ scaling Shot.factor
    split
    · rename_i h; unfold v;rw [h,norm_zero];positivity
    rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _
  have ht := d.current_128 hk hk X (hr.jet X _ p.bound) (hr.motion X hk _ p.bound)
  have he := ht.mean (by decide)
  have hb := p.cube_cost (h₀) hu (d.fit.pos hk) (M*Real.log N) (d.oldMean hk X) x
  have hh := Shot.readingCost_pos (M*Real.log N)
  have hp := a.positive
  refine le_trans ?_ (bill_upper (by linarith only [s.large] : 1 ≤ A) hσ hx
    (norm_nonneg _) (rowCost_nn β M N) hC hr.first)
  refine div_le_div_of_nonneg_right (hb.trans ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ Shot.readingCost (M*Real.log N)*a.S)).trans ?_)) hσ.le
  have hu := kineticCost_nn s
  rw [←mul_assoc,mul_assoc (Shot.readingCost _) a.S,mul_div_cancel₀ _ hp.ne']
  have hb := q.beta
  refine le_trans (b:=Shot.readingCost (M*Real.log N) * (4/β^2) *
    ((kineticCost s + Real.exp ((historyExponent m+10)*A))*‖v‖ +
      Real.exp ((historyExponent m+39)*A)*σ)) (le_of_eq ?_) ?_
  · unfold σ v;ring
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hh (by norm_num : (1:ℝ) ≤ 2)) (by positivity)) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
