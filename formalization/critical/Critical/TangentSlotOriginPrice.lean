import Critical.TangentSlotMeasured
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseOriginPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseOriginPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseOriginPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
theorem origin_pulse_price (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (p : PT)
    {V : (ℕ → Ω) → Op} {χ τ : ℝ} (hτ : 0 < τ) (hH : 0 ≤ H)
    (ht : a.S ≤ A^o * τ)
    (hc : 2*(2*Reading.pulseCost/β)^2*A^o ≤ Real.exp (offsetGain χ/4*A))
    (hV : Capped μ 128 V (2*Real.exp (offsetGain χ/4*A)*H/τ)) :
    Capped μ 128 (pulseChange a 0 V p) (strip χ A*H/a.S^3) := by
  let c := 2*Reading.pulseCost/β
  have hs := a.positive
  have hp := a.pos
  have he (z : ℕ → Ω) (x : UnitTorus) : ‖a.G z (normalPulse a x)‖ ≤ c/a.S := by
    refine ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 _).trans ?_
    refine (mul_le_mul_of_nonneg_left (pulse_norm a hu x)
      (div_pos hs hp).le).trans_eq ?_
    unfold c
    field_simp; ring
  have hy (z : ℕ → Ω) : ‖pulseChange a 0 V p z‖ ≤ (c/a.S)^2 * ‖V z‖ := by
    rw [pulseChange,Pi.zero_apply,sub_zero,sq,mul_assoc,mul_comm (c/a.S) ‖V z‖]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (he z p.1) (((V z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (he z p.2) (norm_nonneg _))) (norm_nonneg _)
        ((norm_nonneg _).trans (he z p.1)))
  refine (hV.weighted (sq_nonneg _) (.of_forall hy)).mono ?_
  have hh : 2*c^2*a.S ≤ Real.exp (offsetGain χ/4*A)*τ := by
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*c^2)).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hc hτ.le)
  calc
    _ = (2*c^2*a.S) * (Real.exp (offsetGain χ/4*A)*H) / (τ*a.S^3) := by
      field_simp; ring
    _ ≤ Real.exp (offsetGain χ/4*A)*τ * (Real.exp (offsetGain χ/4*A)*H) / (τ*a.S^3) := by
      gcongr
    _ = _ := by
      rw [strip,show offsetGain χ/2*A=offsetGain χ/4*A+offsetGain χ/4*A by ring,Real.exp_add]
      field_simp; ring

theorem pulse_reserve (o : ℕ) {χ : ℝ} (hχ : 0 < χ) (β : ℝ) :
    ∀ᶠ A in atTop, 2*(2*Reading.pulseCost/β)^2*A^o ≤ Real.exp (offsetGain χ/4*A) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑o:ℝ)
    (offsetGain χ/4) (div_pos (offset_pos hχ) (by norm_num))).const_mul
      (2*(2*Reading.pulseCost/β)^2)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one)] with A ha
  change _*(A^(↑o:ℝ)*Real.exp (-(offsetGain χ/4)*A)) ≤ 1 at ha
  rwa [Real.rpow_natCast,neg_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at ha

end Board
end Gauge
end Critical.Shield.Method.Vary
