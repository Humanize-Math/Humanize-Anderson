import Critical.TangentSlotPulseCapped
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseCoeffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotPulseCoeffSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseCoeffBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



theorem pulse_coeff (m : Method q.setup) (o r : ℕ) {γ χ : ℝ} (hγ : 0 < γ) (hχ : 0 < χ)
    (D c : ℝ) :
    ∀ᶠ A in atTop, ∀ {H : ℝ}, 0 ≤ H →
      (2*D^2*(q.setup.M*A^o)) * ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*
        (Real.exp (offsetGain χ/8*A)*(A^r*H))))+
        D^2*Real.exp (-(γ*A^2))*(4*(Real.exp (c*A)*H)) ≤ strip χ A*H/2 := by
  let L : ℝ := 2*D^2*q.setup.M*q.setup.loss.K*sensorBudget m 2
  let k := (o+1)+((o+2)*4)+r
  let δ := offsetGain χ/8
  have hd : 0 < δ := div_pos (offset_pos hχ) (by norm_num)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (3*δ)
    (by positivity)).const_mul L
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (c/γ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
      (half_pos (offset_pos hχ)))).eventually (eventually_ge_atTop (16*D^2))]
    with A ha hc he hu H hh
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at he
  have hk := q.setup.loss.pos
  have hp := q.setup.nonneg
  have h₁ : (2*D^2*(q.setup.M*A^o)) * ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*
      (Real.exp (offsetGain χ/8*A)*(A^r*H)))) ≤ strip χ A*H/4 := by
    calc
      _ ≤ (2*D^2*(q.setup.M*A^o)) * ((q.setup.loss.K*A)*(sensorBudget m 2*A^((o+2)*4)*
          (Real.exp (offsetGain χ/8*A)*(A^r*H)))) := by gcongr; exact gate_poly m o ha
      _ = L*A^k*Real.exp (δ*A)*H := by
        unfold k
        rw [pow_add _ _ r,pow_add _ (o+1) ((o+2)*4),pow_succ _ o]
        unfold L δ
        ring
      _ ≤ 1/4*Real.exp (3*δ*A)*Real.exp (δ*A)*H := by gcongr
      _ = _ := by
        rw [mul_assoc (1/4:ℝ),← Real.exp_add,show 3*δ*A+δ*A=offsetGain χ/2*A by unfold δ;ring]
        unfold strip
        ring
  have h₂ : Real.exp (-(γ*A^2))*Real.exp (c*A) ≤ 1 := by
    rw [←Real.exp_add, Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hc)
      (zero_le_one.trans ha)]
  change 16*D^2 ≤ Real.exp (A*(offsetGain χ/2)) at hu
  rw [mul_comm A] at hu
  have hv : 16*D^2 ≤ strip χ A := hu
  linarith only [h₁,mul_le_mul_of_nonneg_right hv hh,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg D) hh)]

end Board
end Gauge
end Critical.Shield.Method.Vary
