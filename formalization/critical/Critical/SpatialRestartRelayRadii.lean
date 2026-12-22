import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelaySavings
import Critical.TangentSlotNearSaving
import Critical.TangentSlotNearLag
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayRadiiFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayRadiiSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayRadiiBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


open Asymptotics Real

theorem relay_room (a : PulseLensCharges q) (hM : 0 < M) :
    ∀ᶠ N in atTop, ∀ {A θ C r t : ℝ}, 1 ≤ N → N ≤ A → Regime C N θ →
      0 < r → 0 < t → N^θ/2 ≤ t/r → t/r ≤ (N^θ)^2 →
      let R := M*Real.log N*t
      2*r ≤ t ∧ t^2/r^2 ≤ A ∧ t ≤ A*r ∧ N^(θ/2) ≤ R/r ∧
        R ≤ A*r ∧ a.κ/6000*(R/r) ≤ A ∧ a.κ/6000*(R/t) ≤ A := by
  let L := min 1 (6000/a.κ)
  have hL : 0 < L := by have := a.hκ; unfold L; positivity
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ) < L/M by positivity))
  filter_upwards [he, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2/M))]
    with N he hlog A θ C r t hn ha h hr ht hl hu
  intro R
  have hn' := zero_lt_one.trans_le hn
  have hh : 2 ≤ M*Real.log N := by
    have := (div_le_iff₀ hM).mp hlog
    linarith
  have hb : 2 ≤ t/r := by linarith only [h.low,hl]
  have hb' := (le_div_iff₀ hr).mp hb
  have hc : t/r ≤ N^(1/2:ℝ) := by
    refine hu.trans ?_
    rw [← Real.rpow_mul_natCast hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [h.short])
  have hd : t^2/r^2 ≤ A := by
    rw [←div_pow]
    refine (pow_le_pow_left₀ (by positivity) hc 2).trans ?_
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
    exact ha
  have hg : R/r = M*Real.log N*(t/r) := by rw [←mul_div_assoc]
  have hv : R/r ≤ L*A := by
    have hi := (div_le_iff₀ (Real.rpow_pos_of_pos hn' ((1:ℝ)/2))).mp he
    have hi' : M*Real.log N ≤ L*N^(1/2:ℝ) := by
      convert mul_le_mul_of_nonneg_left hi hM.le using 1
      field_simp
    rw [hg]
    refine (mul_le_mul hi' hc (by positivity) (by positivity)).trans ?_
    rw [mul_assoc, ←sq, ←Real.rpow_mul_natCast hn'.le]
    norm_num
    exact mul_le_mul_of_nonneg_left ha hL.le
  have hy : a.κ/6000*(R/r) ≤ A := by
    have hz := hv.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hn'.le.trans ha))
    have hx := mul_le_mul_of_nonneg_left hz (div_nonneg a.hκ.le (by norm_num : (0:ℝ) ≤ 6000))
    convert hx using 1
    have := a.hκ
    field_simp
    ring
  have hrr : 0 ≤ R := mul_nonneg (by linarith) ht.le
  refine ⟨hb', hd, ?_, ?_, (div_le_iff₀ hr).mp (hv.trans (by
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hn'.le.trans ha)).trans (one_mul _).le)),
    hy, ?_⟩
  · exact (div_le_iff₀ hr).mp (hc.trans ((Real.rpow_le_self_of_one_le hn
      (by norm_num : (1:ℝ)/2 ≤ 1)).trans ha))
  · rw [hg]
    exact (Real.rpow_le_rpow_of_exponent_le hn
      (show θ/2 ≤ θ by linarith only [h.power])).trans
        (by linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ t/r by positivity),hl])
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hrr hr
    (by linarith only [hb',hr])) (div_nonneg a.hκ.le (by norm_num))).trans hy

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem relay_face (h : Regime C N θ) (hj : j ≤ endIndex)
    (hi : i = j-(pdepth θ 32+1)) (hij : pdepth θ 32 < j) :
    A^32*rad i < rad j ∧ A^8*Real.sqrt (s.grid.t (indices i+1)) ≤ 2*rad j ∧
      indices i < indices j := by
  have hl : i ≤ j := by omega
  have hi' := hl.trans hj
  have hN : 2 ≤ N := by linarith only [s.large,d.fit.high]
  have hA : 1 ≤ A := by linarith only [s.large]
  have hg : A^32*rad i < rad j := by
    by_contra! hh
    have hz := span_depth d.fit hN hj hl hh
    omega
  have hr : Real.sqrt (s.grid.t (indices i+1)) ≤ 2*rad i := (d.scheduled_radius h hi').2.2
  have hv := d.fit.pos hi'
  refine ⟨hg,?_,?_⟩
  · have hz := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by decide : 8 ≤ 32)) hv.le
    linarith only [mul_le_mul_of_nonneg_left hr (pow_nonneg s.pos.le 8),hg,hz]
  have hlt : 2*rad i < rad j := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((by linarith only [s.large] : 2 ≤ A).trans (le_self_pow₀ hA (by decide : (32:ℕ) ≠ 0))) hv.le) hg
  refine lt_of_le_of_ne (d.level_le hj hl h) ?_
  intro he
  have hh := (d.scheduled_radius h hj).2.1
  change indices i = indices j at he
  change rad j ≤ Real.sqrt (s.grid.t (indices j+1)) at hh
  rw [← he] at hh
  exact (not_le.mpr hlt) (hh.trans hr)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem relay_face_price (hr : ReadySwitch s) (hπ : 200*Real.pi ≤ A)
    (hi : i ≤ endIndex) :
    (d.site hi).S⁻¹ ≤ Real.exp A^6 ∧ Alarm.Thermal.Slender (rtime i) ∧ rad i ≤ 1 := by
  have hh := s.scheduled d.fit d.small hi
  have hs := hr.2.2 d.room.self_of_nhds hh.bound hh.arc
  have hl := d.radius_upper hi
  have ht := s.pos
  have hm : Real.exp (rtime i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hl,ht])
  refine ⟨?_,⟨hm,?_⟩,by rwa [Real.exp_log (d.fit.pos hi)] at hm⟩
  · change (RealAxis.HeatSymbol.time (-(Real.log (Tangent.Radii.radius N A θ i))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hs.start
  rw [←le_div_iff₀ (Real.exp_pos _),one_div,←Real.exp_neg]
  linarith only [hπ,hl,Real.add_one_le_exp (-(rtime i))]

end Board
end Gauge
end Critical.Shield.Method.Vary
