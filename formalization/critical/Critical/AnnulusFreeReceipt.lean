import Critical.AnnulusFreeConcrete
import Critical.AnnulusFreeShortage
import Critical.AnnulusFrozenRetained
import Critical.AnnulusEvenWalk
import Critical.AnnulusEvenNormalize
import Critical.TangentThirdConveyor
import Critical.AnnulusPointRoute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance actualWhirlBillsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance actualWhirlBillsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance actualWhirlBillsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric



open Shot.Backheat Room FreeSum
local notation "L₀" => 256*(1+|M|)
local notation "N₀" => (256*(1+|M|)*Real.log N/(ord:ℝ))
local notation "Q₀" => allowance N θ
local notation "K₀" => localCap N θ
local notation "σ₀" => scaling w A (r₀) X

theorem live_reserve_tail (hn : 64 ≤ N) (ha : N ≤ A) (hh : 0 ≤ H) :
    Real.exp (-A)*H ≤ reserve N H := by
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  have hu : N⁻¹ ≤ N^(-1/8:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have he : Real.exp A ≥ 8*N := by
    have h := Real.add_one_le_exp (A/2)
    have h₁ : 0 ≤ A/2 := by linarith
    have h₂ : (A/2)^2 ≤ (Real.exp (A/2))^2 :=
      pow_le_pow_left₀ h₁ (by linarith only [h]) _
    rw [sq (Real.exp _),←Real.exp_add,add_halves] at h₂
    exact le_trans (by nlinarith only [ha,hn,mul_le_mul_of_nonneg_right ha hp.le,
      mul_le_mul_of_nonneg_left ha (hp.le.trans ha)]) h₂
  rw [reserve,Real.exp_neg,← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ hh
  calc
    _ ≤ (8*N)⁻¹ := inv_anti₀ (by positivity) he
    _ = N⁻¹/8 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (hu.trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hn' (by norm_num)))) (by norm_num)

theorem idle_row_charge (hj : j < endIndex)
    (hv : forward (r₀) w.2.1.2.1 X = 0) (t : UnitTorus) :
    Even.Bound ν₀ 128 ((d.walk X (j+1) j).read t) (0 / (σ₀)) := by
  let V (l : ℕ) := (Room.motionBudget s:ℝ)*‖(h₀).combined (coord (endLevel+1)) l‖
  let R := ∑ l ∈ Finset.range (s.grid.k+1), V l
  have hv' (l) : 0 ≤ V l := mul_nonneg (NNReal.coe_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => hv' _
  have hb (l) (hl : l ≤ s.grid.k) : V l ≤ R :=
    Finset.single_le_sum (f:=V) (fun _ _ => hv' _) (Finset.mem_range.mpr (Nat.lt_succ.mpr hl))
  have hz : d.JetCap X 0 := by
    intro l _
    rw [hv,zero_mul]
    simpa only [map_zero] using
      (Even.Bound.zero (μ:=ν₀) (p:=128) (H:=Op)).capped
  have hu := d.walk_128 X hz le_rfl hr hb hj.le _ (s.scheduled d.fit d.small hj.le).bound
  have ha := d.row_reduce (k:=j+1) hj X (Nat.lt_succ_self j) hz hu t
  simp only [initialBill,hv,norm_zero,mul_zero,zero_mul,sub_zero,add_zero] at ha
  exact ha

theorem signal_price (hr : d.Retention) (hs : d.SafeCost) (hj : j < endIndex)
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (t : UnitTorus) (i : C₁) :
    Bill ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (4*cellPrice N M * ((load₀).D j X + reserve N H/2)) := by
  have hD := (d.reading_nonnegative X j hj.le).1
  have h₀' := live_reserve_tail hn d.fit.low hh
  have h₁ : 0 ≤ reserve N H := (mul_nonneg (Real.exp_pos _).le hh).trans h₀'
  have h₂ : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · have hi := d.row_extreme hj X t i (d.idle_row_charge hj hx _)
    exact hi.mono (by rw [zero_add]; positivity)
  have hc := (balancing_norm s.pos.le hx).trans hv
  have hi := d.row_extreme hj X t i (d.retained_row (k:=j+1) hr hs hj
    (Nat.lt_succ_self j) hh hv hc _)
  apply hi.mono
  change cellPrice N M * _ + cellPrice N M * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₀' h₂]

structure Genuine (hj : j < endIndex)
    (X : TangentV) (H : ℝ) (t : UnitTorus) : Prop where
  positive : 1 ≤ K₀
  cost : 2*K₀^2 ≤ Q₀
  unit : ∀ i, ‖d.rowBasis hj t i‖ ≤ 1
  primitive : ∀ i,
    Bill ν₀ (fun z => ‖Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z‖) (K₀*((load₀).D j X + reserve N H/2))
  signal : Row (OffBall.regions W).completed t (N₀) (Q₀*((load₀).D j X + reserve N H/2))
      (fun i z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z)
  noise : Row (OffBall.regions W).completed t (N₀) (Q₀) (d.rowNoise hj t)

theorem genuine (hr : d.Retention) (hs : d.SafeCost) (hj : j < endIndex)
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage N θ M) (hw : normalPrice ≤ Q₀) (t : UnitTorus) :
    d.Genuine hj X H t := by
  letI := d.slice_pos hj
  have hp : (0:ℝ) < ord := by exact_mod_cast NeZero.pos (ord)
  have hD := (d.reading_nonnegative X j hj.le).1
  have h₀' := live_reserve_tail hn d.fit.low hh
  have h₁ : 0 ≤ reserve N H := (mul_nonneg (Real.exp_pos _).le hh).trans h₀'
  have hR : 0 ≤ ((load₀).D j X + reserve N H/2) := by positivity
  have hQ := hq.low
  have hK : 0 ≤ Q₀ := (by positivity : 0 ≤ 2*K₀^2).trans hq.square
  have hi (i : C₁) := d.signal_price hr hs hj hn hh hv t i
  have hj' (i : C₁) := (hi i).mono (mul_le_mul_of_nonneg_right hq.cash hR)
  have hsys : 16*(M*Real.log N)/(ord:ℝ) ≤ N₀ := by
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hlog := hq.scale
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self M)
      (zero_le_one.trans hlog),mul_nonneg (abs_nonneg M) (zero_le_one.trans hlog),hlog]
  refine ⟨hq.low,hq.square,?_,?_,?_,?_⟩
  · intro i
    exact (test_one (endLevel) (FreeSum.tile t i) (inv_pos.mpr hp)).le
  · intro i
    refine (d.row_primitive hj X t i (hi i)).mono ?_
    have hl : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,hq.budget]) hR
  · refine ⟨mul_nonneg hK hR,
      ⟨fun i => (hj' i).meas, d.row_zero hj X t, ?_, ?_⟩,
      fun i => measurable_const.mul (d.row_window hj X t i hsys)⟩
    · exact fun i => ⟨(hj' i).meas.aestronglyMeasurable,
        (hj' i).bound.trans_lt ENNReal.ofReal_lt_top⟩
    intro i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj' i).bound).trans_eq
      (ENNReal.toReal_ofReal (hj' i).nn)
  · refine scalar_row W (endLevel) t ?_ hw
    rw [← one_div,div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith only [hq.scale,abs_nonneg M]

end Board
end Gauge
end Critical.Shield.Method.Vary
