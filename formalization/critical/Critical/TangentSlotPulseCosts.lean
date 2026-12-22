import Critical.TangentSlotPulseCoeff
import Critical.TangentSlotPulseNoise
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseCostsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseCostsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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




def PulseCost (q : Plan β) (o : ℕ) (A χ c c' γ L u : ℝ) :=
  ∀ {l : ℕ} {S H : ℝ}, (l:ℝ) ≤ q.setup.loss.K*A →
    0 < S → S ≤ 1 → 0 ≤ H →
    let F := Real.exp (offsetGain χ/8*A)
    pulseLinePrice q l F F / S^3 * (A^o*H) +
      3*(L/S)*((L/S)*Real.exp (-(γ*A^2))) *
        (2*(Real.exp (c*A)*H) + Real.exp (c'*A)*(A^o*H)) +
      (L/S)^2*(2*Real.exp ((u+16)*A)*H*Real.exp (-(2*(u+16)*A))) ≤
        strip χ A * H /2/S^3

private theorem broad_fee {S H F A u T L : ℝ} (ha : 1 ≤ A) (hf : 1 ≤ F)
    (hs : 0 < S) (hu : S ≤ 1) (hh : 0 ≤ H) (ho : 0 ≤ u) (o : ℕ)
    (hc : Real.exp (-T)*Real.exp (c*A) ≤ 1)
    (hc' : Real.exp (-T)*Real.exp (K*A) ≤ 1) :
    3*(L/S)*((L/S)*Real.exp (-T)) *
        (2*(Real.exp (c*A)*H) + Real.exp (K*A)*(A^o*H)) +
      (L/S)^2*(2*Real.exp ((u+16)*A)*H*Real.exp (-(2*(u+16)*A))) ≤
        (11*L^2)*F^2*A^(o+1)*H/S^3 := by
  have hp := one_le_pow₀ (n:=o) ha
  have hq := one_le_pow₀ (n:=2) hf
  let V := F^2*A^(o+1)
  have he : A^o ≤ V :=
    (pow_le_pow_right₀ ha (by omega : o ≤ o+1)).trans
      (le_mul_of_one_le_left (by positivity) hq)
  have hv := hp.trans he
  have h₁ : Real.exp (-T)*Real.exp (c*A)*S ≤ V :=
    (mul_le_one₀ hc hs.le hu).trans hv
  have h₂ : Real.exp (-T)*Real.exp (K*A)*S*A^o ≤ V :=
    (mul_le_of_le_one_left (by positivity) (mul_le_one₀ hc' hs.le hu)).trans he
  have h₃ : Real.exp ((u+16)*A)*Real.exp (-(2*(u+16)*A))*S ≤ V := by
    refine (mul_le_one₀ ?_ hs.le hu).trans hv
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [mul_nonneg (show 0 ≤ u+16 by linarith only [ho]) (zero_le_one.trans ha)]
  rw [le_div_iff₀ (pow_pos hs _)]
  have hw : 0 ≤ L^2*H := by positivity
  calc
    _ = (6*(Real.exp (-T)*Real.exp (c*A)*S) + 3*(Real.exp (-T)*Real.exp (K*A)*S*A^o) +
        2*(Real.exp ((u+16)*A)*Real.exp (-(2*(u+16)*A))*S))*(L^2*H) := by
      field_simp
      ring
    _ ≤ (11*V)*(L^2*H) := mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂,h₃]) hw
    _ = _ := by unfold V; ring

theorem pulse_cost (q : Plan β) (o : ℕ) {χ γ : ℝ} (hχ : 0 < χ) (hγ : 0 < γ)
    (c c' L : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∀ᶠ A in atTop, PulseCost q o A χ c c' γ L u := by
  let δ := offsetGain χ/8
  let T := 8+q.setup.loss.K*(pulseConst/β)*q.setup.M
  let V := T+11*L^2
  have hd : 0 < δ := div_pos (offset_pos hχ) (by norm_num)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((o+1:ℕ):ℝ) (2*δ)
    (by positivity)).const_mul V
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (c/γ),
    eventually_ge_atTop (c'/γ),he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with A ha hc hc' he l S H hl hs hS hH F
  have hf : 1 ≤ F := Real.one_le_exp_iff.mpr (mul_nonneg hd.le (zero_le_one.trans ha))
  have h₁ (x : ℝ) (hx : x/γ ≤ A) : Real.exp (-(γ*A^2))*Real.exp (x*A) ≤ 1 := by
    rw [←Real.exp_add, Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hx)
      (zero_le_one.trans ha)]
  have hcost : pulseLinePrice q l F F ≤ T*F^2*A := by
    have hp := q.setup.nonneg
    have hb := pulse_const_nonneg
    have hβ := q.beta
    have hf' : F ≤ F^2*A := (le_self_pow₀ hf (by norm_num : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) ha)
    calc
      _ ≤ 8*(F^2*A)+(q.setup.loss.K*A)*(pulseConst/β)*q.setup.M*F*F := by
        unfold pulseLinePrice
        gcongr
      _ = _ := by unfold T; ring
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at he
  rw [add_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcost
    (by positivity : 0 ≤ S^3)) (mul_nonneg (pow_nonneg (zero_le_one.trans ha) o) hH))
    (broad_fee (L:=L) ha hf hs hS hH hu o (h₁ c hc) (h₁ c' hc'))).trans ?_
  calc
    _ = V*A^(o+1)*F^2*H/S^3 := by unfold V; rw [pow_succ A o];ring
    _ ≤ 1/2*Real.exp (2*δ*A)*F^2*H/S^3 := by gcongr
    _ = _ := by
      change 1/2*Real.exp (2*δ*A)*Real.exp (δ*A)^2*H/S^3 = _
      rw [sq,mul_assoc (1/2:ℝ),← Real.exp_add,← Real.exp_add,
        show 2*δ*A+(δ*A+δ*A) = offsetGain χ/2*A by unfold δ;ring]
      unfold strip
      ring
end Board
end Gauge
end Critical.Shield.Method.Vary

