import Critical.TangentSlotNearSaving
import Critical.TangentSlotNearDecay
import Critical.MeterSensorSilent
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearSpendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearSpendSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearSpendBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

theorem leg_small (a : LensCharges q) (hθ : 0 < θ) (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A g H S r R Y ρ F : ℝ}, 1 ≤ N → N ≤ A → A ≤ 2*N →
      1 ≤ g*A → 0 ≤ H → 0 < S → 0 < r → r^2/S ≤ A^o → 0 ≤ Y →
      Y ≤ Real.exp (a.κ/12000*N^(θ/2))*H →
      1 ≤ F → ρ ≤ a.κ/6000 → Cubic.Warm.zone N F θ (r^2) ≤ R →
      legCost a.hκ a.L r S Y R ≤
        insertionRate N*g^2*H/(r^2)^3/128*Cubic.Warm.loss N ρ F (r^2) R := by
  let L := feeRate a.hκ*a.L^2
  have hh := a.hκ
  filter_upwards [gain_power hθ (by positivity : 0 < a.κ/12000) (o*5+5) (128*L)]
    with N hc A g H S r R Y ρ F hn hl hu hg hH hS hr hS' hY hy hF hρ hz
  have hp := zero_lt_one.trans_le (hn.trans hl)
  have hn' := zero_lt_one.trans_le hn
  have hi : (A^5)⁻¹ ≤ insertionRate N*g^2 := by
    have hg' : A⁻¹ ≤ g := (inv_le_iff_one_le_mul₀ hp).mpr hg
    rw [insertionRate,show (A^5)⁻¹ = (A^3)⁻¹*(A⁻¹)^2 by field_simp; ring]
    exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hn'.le hl 3))
      (pow_le_pow_left₀ (by positivity) hg' 2) (by positivity) (by positivity)
  have hL : 0 ≤ L := mul_nonneg (feeRate_nn _) (sq_nonneg _)
  let x := R/r
  have hx : N^(θ/2) ≤ x := by
    rw [Cubic.Warm.zone,Real.sqrt_sq hr.le] at hz
    refine le_trans (le_add_of_nonneg_right (Real.log_nonneg hn)) ?_
    exact (le_mul_of_one_le_left (add_nonneg (Real.rpow_nonneg hn'.le _) (Real.log_nonneg hn))
      hF).trans ((le_div_iff₀ hr).mpr hz)
  have hx' := (Real.rpow_pos_of_pos hn' _).trans_le hx
  let e := Real.exp (a.κ/12000*x)
  have hv : L*(r^2/S)^5 ≤ insertionRate N*g^2*e/128 := by
    have ha := hc hp hu hx
    rw [pow_add,pow_mul] at ha
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 128 by norm_num)
    rw [div_mul_cancel₀ _ (by norm_num)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (show 0 ≤ e from (Real.exp_pos _).le))
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    rw [mul_assoc _ 128 (A^5)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hS' 5) hL) (show 0 ≤ 128*A^5 by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) ha
    ring
  have hq : e*e*quietRate a.κ R r ≤ Cubic.Warm.loss N ρ F (r^2) R := by
    rw [Cubic.Warm.loss,Real.sqrt_sq hr.le]
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_rpow hn (zero_le_one.trans hF)))
    change e*e*Real.exp (-(a.κ/3000*x)) ≤ Real.exp (-(ρ*x))
    unfold e
    rw [← Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hρ hx'.le]
  have hy' : Y ≤ e*H :=
    hy.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx (by positivity))) hH)
  have hlo := quietRate_pos a.κ R r
  have he : 0 < e := Real.exp_pos _
  have hpos : 0 ≤ insertionRate N*g^2 := (by positivity : 0 ≤ (A^5)⁻¹).trans hi
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul hv hy' hY (by positivity)) (by positivity : 0 ≤ (r^2)^3))
      hlo.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq (by positivity))
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
