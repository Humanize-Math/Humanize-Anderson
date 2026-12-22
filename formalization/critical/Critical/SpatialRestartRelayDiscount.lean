import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayLenses
import Critical.TangentSlotNearEarlyMix
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayDiscountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayDiscountSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayDiscountBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


open Asymptotics

theorem relay_decay {δ : ℝ} (hd : 0 < δ) (o : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A x H : ℝ}, N ≤ A → A ≤ 2*N → 0 ≤ H →
      ((5*o+81:ℕ):ℝ)*Real.log N ≤ x →
      C*A^(5*o)*Real.exp (-x)*H ≤ N^(-80:ℝ)*H ∧
        C*A^(5*o)*Real.exp (-(δ*A))*H ≤ N^(-80:ℝ)*H := by
  let L : ℝ := ((5*o+81:ℕ):ℝ)
  have hL : 0 < L := by unfold L; positivity
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ) < δ/L by positivity))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C*2^(5*o)),he]
    with N hn hl hh A x H ha hu hH hx
  have hN := zero_lt_one.trans_le hn
  have hA := hN.trans_le ha
  have hb : C*A^(5*o) ≤ N^(5*o+1) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hu (5*o)) hc).trans ?_
    rw [mul_pow,←mul_assoc,pow_succ']
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have small (y : ℝ) (hy : L*Real.log N ≤ y) :
      C*A^(5*o)*Real.exp (-y)*H ≤ N^(-80:ℝ)*H := by
    refine mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_) hH
    rw [←Real.exp_log (show 0 < N^(5*o+1) by positivity),
      Real.log_pow,Real.rpow_def_of_pos hN,←Real.exp_add,Real.exp_le_exp]
    unfold L at hy
    push_cast at hy ⊢
    linarith only [hy]
  refine ⟨small x hx,small _ ?_⟩
  rw [Real.rpow_one,div_le_div_iff₀ hN hL] at hh
  exact (mul_comm _ _).trans_le (hh.trans (mul_le_mul_of_nonneg_left ha hd.le))

def relayThreshold (γ : ℝ) (o : ℕ) := 2*((5*o+81:ℕ):ℝ)/γ

theorem relay_discount {γ : ℝ} (hg : 0 < γ) (o : ℕ)
    (hm : relayThreshold γ o ≤ M) :
    ∀ᶠ N in atTop, ∀ {A S H : ℝ}, N ≤ A → A ≤ 2*N → 0 ≤ H → 0 < S →
      let P := 12*(A^o)^2
      let D := A^o * H/S
      let E := Real.exp (-(γ*(M*Real.log N)))
      2*((S^3*earlyCost P E S)*(2*D)) ≤ N^(-80:ℝ)*H ∧
      4*P^2*S*(2*D)*Real.exp (-(A/(80*256))) ≤ N^(-80:ℝ)*H := by
  let G := 16*(24*Rings.ringGain^2+2)
  have hG : 0 ≤ G*4*12^2 := by unfold G;positivity
  have hδ : (0:ℝ) < 1/(80*256) := by norm_num
  have hwidth := (div_le_iff₀' hg).mp hm
  filter_upwards [relay_decay hδ o hG,relay_decay hδ o (by norm_num : (0:ℝ) ≤ 8*12^2),
    eventually_ge_atTop (1:ℝ)] with N h₁ h₂ hn A S H ha hu hH hs P D E
  let x := γ*(M*Real.log N)/2
  have hx : ((5*o+81:ℕ):ℝ)*Real.log N ≤ x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hwidth (Real.log_nonneg hn)]
  have he : Real.sqrt E = Real.exp (-x) := by
    unfold E
    rw [Real.sqrt_eq_rpow,←Real.exp_mul]
    congr 1
    unfold x
    ring
  constructor
  · refine le_trans (le_of_eq ?_) (h₁ ha hu hH hx).1
    unfold earlyCost
    rw [he,Nat.mul_comm 5 o,pow_mul]
    unfold P D G
    field_simp
    ring
  refine le_trans (le_of_eq ?_) (h₂ ha hu hH hx).2
  rw [Nat.mul_comm 5 o,pow_mul,show (1:ℝ)/(80*256)*A=A/(80*256) by ring]
  unfold P D
  field_simp
  ring

theorem relay_merge :
    ∀ᶠ N in atTop, ∀ {H : ℝ}, 0 ≤ H →
      N^(-80:ℝ)*H + 2*(2*(N^(-1/5:ℝ)*H)) ≤ N^(-1/6:ℝ)*H := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/30)).eventually (eventually_ge_atTop 5)]
    with N hn hh H hH
  have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (-80:ℝ) ≤ -1/5)) hH
  have h₂ := mul_le_mul_of_nonneg_left hh (show 0 ≤ N^(-1/5:ℝ) by
    have := zero_lt_one.trans_le hn; positivity)
  rw [←Real.rpow_add (zero_lt_one.trans_le hn),show (-1/5:ℝ)+1/30=-1/6 by norm_num] at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hH]

end Board
end Gauge
end Critical.Shield.Method.Vary
