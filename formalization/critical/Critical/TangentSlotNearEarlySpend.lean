import Critical.TangentSlotNearSpend
import Critical.TangentSlotNearEarlyCost
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEarlySpendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearEarlySpendSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearEarlySpendBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

open Rings

/-- All polynomial costs at the microscopic end are absorbed by the available
separation. No compactness constant depends on the number of grid cells. -/
theorem early_spend (hθ : 0 < θ) {γ : ℝ} (hγ : 0 < γ) (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A g H r R ρ F : ℝ}, 1 ≤ N → N ≤ A → A ≤ 2*N →
      1 ≤ g*A → 0 ≤ H → 0 < r →
      1 ≤ F → ρ ≤ γ/4 → Cubic.Warm.zone N F θ (r^2) ≤ R →
      Shot.earlyCost (12*(A^o)^2) (Real.exp (-(γ*(R/r)))) (r^2) * (2*(A^o*H/r^2)) ≤
        insertionRate N*g^2*H/(r^2)^3/8*Cubic.Warm.loss N ρ F (r^2) R/8 := by
  let L := 16*(24*ringGain^2+2)*(12:ℝ)^2*2
  filter_upwards [gain_power hθ (by positivity : 0 < γ/4) (5*o+5) (64*L)]
    with N hc A g H r R ρ F hn hl hu hg hH hr hF hρ hz
  have hp := zero_lt_one.trans_le (hn.trans hl)
  have hn' := zero_lt_one.trans_le hn
  have hi : (A^5)⁻¹ ≤ insertionRate N*g^2 := by
    have hg' : A⁻¹ ≤ g := (inv_le_iff_one_le_mul₀ hp).mpr hg
    rw [insertionRate,show (A^5)⁻¹ = (A^3)⁻¹*(A⁻¹)^2 by field_simp; ring]
    exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hn'.le hl 3))
      (pow_le_pow_left₀ (by positivity) hg' 2) (by positivity) (by positivity)
  have hL : 0 ≤ L := by unfold L; positivity
  let x := R/r
  have hx : N^(θ/2) ≤ x := by
    rw [Cubic.Warm.zone,Real.sqrt_sq hr.le] at hz
    refine le_trans (le_add_of_nonneg_right (Real.log_nonneg hn)) ?_
    exact (le_mul_of_one_le_left (add_nonneg (Real.rpow_nonneg hn'.le _) (Real.log_nonneg hn))
      hF).trans ((le_div_iff₀ hr).mpr hz)
  have hx' := (Real.rpow_pos_of_pos hn' _).trans_le hx
  let e := Real.exp (γ/4*x)
  have he : 0 < e := Real.exp_pos _
  have hv : L*(A^o)^5 ≤ insertionRate N*g^2*e/64 := by
    have ha := hc hp hu hx
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 64 by norm_num)
    rw [div_mul_cancel₀ _ (by norm_num)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi he.le)
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    rw [pow_add,mul_comm 5 o,pow_mul] at ha
    exact le_trans (le_of_eq (by ring)) ha
  have hq : e*Real.sqrt (Real.exp (-(γ*x))) ≤ Cubic.Warm.loss N ρ F (r^2) R := by
    rw [Cubic.Warm.loss,Real.sqrt_sq hr.le]
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_rpow hn (zero_le_one.trans hF)))
    change e*Real.sqrt (Real.exp (-(γ*x))) ≤ Real.exp (-(ρ*x))
    unfold e
    have hs : Real.sqrt (Real.exp (-(γ*x))) = Real.exp (-(γ*x)/2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq,←Real.exp_add]
      congr 1
      ring
    rw [hs,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hρ hx'.le]
  have hpos : 0 ≤ insertionRate N*g^2 := (by positivity : 0 ≤ (A^5)⁻¹).trans hi
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv hH) (by positivity : 0 ≤ (r^2)^3))
      (Real.sqrt_nonneg (Real.exp (-(γ*x))))) ?_)
  · unfold Shot.earlyCost L x
    ring
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ insertionRate N*g^2*H/(r^2)^3/8))
    (by norm_num : (0:ℝ) ≤ 8))


end Board
end Gauge
end Critical.Shield.Method.Vary
