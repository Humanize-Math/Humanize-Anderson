import Critical.TangentDuoCrudeLimit
import Critical.AnnulusFreeClippedWindows
import Critical.AnnulusFreeReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeRareTightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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

local instance annulusFreeRareTightSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreeRareTightBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N





theorem rare_integral_exponent {α δ : ℝ} (hn : 64 ≤ N) (ha : N ≤ A) (hlarge : 4*N^260 ≤ Real.exp N)
    (hu : 0 ≤ α) (hα : α ≤ Real.exp A * Real.exp A) (hh : 0 ≤ H) :
    let D := 9*α*(Real.exp ((δ+52)*A)*H)
    (D+D)*Real.exp (-((δ+62)*A)) ≤ N^(-64:ℝ)*H := by
  intro D
  have hn' : 1 ≤ N := by linarith
  have hl : Real.exp (-A) ≤ N^(-64:ℝ) := by
    rw [Real.exp_neg,Real.rpow_neg (by linarith : 0 ≤ N), show (64:ℝ)=(↑(64:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    apply inv_anti₀ (by positivity)
    have hpow := pow_le_pow_right₀ hn' (show (64:ℕ) ≤ 260 by decide)
    linarith only [hpow,hlarge,Real.exp_le_exp.mpr ha,pow_nonneg (zero_le_one.trans hn') 260]
  have ht : 18*α ≤ Real.exp (9*A) := by
    have hu' : 18 ≤ Real.exp (7*A) := by linarith only [hn,ha,Real.add_one_le_exp (7*A)]
    refine (mul_le_mul hu' hα hu (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add,←Real.exp_add]
    ring_nf
  refine le_trans (b:=Real.exp (-A)*H) ?_ (mul_le_mul_of_nonneg_right hl hh)
  calc
    _ = (18*α*Real.exp ((δ+52)*A)*Real.exp (-((δ+62)*A)))*H := by unfold D; ring
    _ ≤ (Real.exp (9*A)*Real.exp ((δ+52)*A)*Real.exp (-((δ+62)*A)))*H := by gcongr
    _ = _ := by rw [←Real.exp_add,←Real.exp_add]; ring_nf

theorem fullRead_tight (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hlarge : 4*N^260 ≤ Real.exp N) (hw : (2*(|M * Real.log N| + 1))^4 ≤ N) :
    ∃ D : ℝ, Bound ν₀ 256 (d.fullRead hj X t i) D ∧
      (D+D)*Real.exp (-((historyExponent m+62)*A)) ≤ N^(-64:ℝ)*H := by
  have hp := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  refine ⟨_,d.fullRead_bound hj t i hb hh hz,rare_integral_exponent hn d.fit.low hlarge
    (mul_nonneg (Shot.readingCost_pos _) (by positivity)) ?_ hy⟩
  have hm' : (2*(|M * Real.log N| + 1))^4 ≤ Real.exp A :=
    by linarith only [hw,d.fit.low,Real.add_one_le_exp A]
  rw [Shot.readingCost,mul_right_comm]
  exact mul_le_mul hm.report hm' (by positivity) (Real.exp_pos _).le

def tight_test (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) : Prop :=
  ∃ U : Set (ℕ → Ω), MeasurableSet U ∧ (ν₀).real U ≤ (N^256)⁻¹ ∧
    ∀ z ∈ d.good, Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X <
      |d.reading hj X (tile t i) z| → z ∈ U

private theorem outlier_trim {x : ℝ} (h : Real.exp (10*A) < |x|) : Shot.trim A x ≠ 0 := by
  have hc := Real.exp_pos (10*A)
  unfold Shot.trim
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    rw [min_eq_left h.le,max_eq_right (by linarith)]
    exact hc.ne'
  rw [abs_of_nonpos hx] at h
  rw [min_eq_right (by linarith),max_eq_left (by linarith)]
  linarith

theorem tight_idle (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (hv : forward (r₀) w.2.1.2.1 X = 0) : d.tight_test hj X t i := by
  let G := {z | z ∈ d.good ∧ Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X <
      |d.reading hj X (tile t i) z|}
  have hh := d.idle_row_charge hj hv (tile t i)
  have he := hh.upper
  rw [zero_div,ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he
  have he' := (eLpNorm_eq_zero_iff hh.measured
    (by norm_num : ((128:ℕ):ℝ≥0∞) ≠ 0)).mp he
  have hz' : ∀ᵐ z ∂ν₀, z ∉ G := by
    filter_upwards [he',d.row_formula (k:=j+1) (Nat.succ_le_of_lt hj) X
      (Nat.lt_succ_self j)] with z hz hrow
    intro hG
    obtain ⟨hg,hu⟩ := hG
    have hc := hrow (tile t i)
    rw [Set.indicator_of_mem hg,hz] at hc
    exact outlier_trim (show Real.exp (10*A) <
      |d.reading hj X (tile t i) z/Shot.factor A (r₀) w.2.1.2.1 X| by
        rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),
          lt_div_iff₀ (Shot.factor_pos _ _ _ _)]
        exact hu) hc.symm
  have hz : (ν₀) G = 0 := by simpa only [not_not,setOf_mem_eq] using ae_iff.mp hz'
  refine ⟨toMeasurable (ν₀) G,measurableSet_toMeasurable _ _,?_,
    fun z hg hu => subset_toMeasurable _ _ (show z ∈ G from ⟨hg,hu⟩)⟩
  rw [measureReal_def,measure_toMeasurable,hz,ENNReal.toReal_zero]
  exact inv_nonneg.mpr (pow_nonneg (zero_le_one.trans d.fit.positive.le) _)

theorem tight_moment (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {B : ℝ} (h : Bound (d.pointLaw j) 128 (d.fullRead hj X t i) B)
    (hB : N^256*B ≤ Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X) :
    d.tight_test hj X t i := by
  let S := (h₀).safe (level s N θ j)
  have hS : MeasurableSet S := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  let Y := S.indicator (d.fullRead hj X t i)
  let r := Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X
  have hr : 0 < r := mul_pos (Real.exp_pos _) (Shot.factor_pos _ _ _ _)
  let U := {z | r ≤ ‖Y z‖}
  have hh : Bound ν₀ 128 Y B := h.indicator hS
  have hm := hh.norm.mean (by decide)
  have hp := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun z => norm_nonneg (Y z)) (hh.norm.integral (by decide)) r
  refine ⟨toMeasurable (ν₀) U,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    apply le_of_mul_le_mul_left _ hr
    rw [Real.norm_eq_abs] at hm
    refine hp.trans (((le_abs_self _).trans hm).trans ?_)
    rw [← div_eq_mul_inv,le_div_iff₀' (pow_pos (zero_lt_one.trans d.fit.positive) 256)]
    exact hB
  intro z hz hu
  refine subset_toMeasurable _ _ ?_
  change r ≤ ‖S.indicator _ z‖
  rw [Set.indicator_of_mem (show z ∈ S from d.safe j hj hz),Real.norm_eq_abs,d.fullRead_good hj X t i hz]
  exact hu.le

private theorem tight_threshold {σ : ℝ} (hN : 64 ≤ N) (ha : N ≤ A)
    (hlarge : 4*N^260 ≤ Real.exp N) (hs : 0 ≤ σ)
    (hh : H ≤ N*σ) (hh' : 0 ≤ H) (hw : cellPrice N M ≤ N)
    (hD : C ≤ H) (hv : σ ≤ readingLimit A*‖forward (r₀) w.2.1.2.1 X‖)
    (hu : forward (r₀) w.2.1.2.1 X ≠ 0) :
    N^256*(2*cellPrice N M*(C + reserve N H/2)) ≤
      Real.exp (10*A)*Shot.factor A (r₀) w.2.1.2.1 X := by
  have hn : 1 ≤ N := by linarith
  have hn' := zero_lt_one.trans_le hn
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice;positivity
  have hr : reserve N H ≤ H := by
    unfold reserve
    rw [←Real.rpow_add hn']
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num : (1/5000:ℝ)+ -1/8 ≤ 0)
    linarith only [hh',mul_le_mul_of_nonneg_right h₁ hh']
  calc
    _ ≤ N^256*(2*cellPrice N M*(2*H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (pow_nonneg hn'.le _)
    _ ≤ N^256*(2*N*(2*(N*σ))) := by gcongr
    _ = 4*N^258*σ := by ring
    _ ≤ 4*N^260*σ := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn (by decide)) (by norm_num)) hs
    _ ≤ Real.exp A*(Real.exp A*‖forward (r₀) w.2.1.2.1 X‖) :=
      readingLimit_clip hn ha (by decide) hlarge (norm_nonneg _) hv
    _ = Real.exp (10*A)*(‖forward (r₀) w.2.1.2.1 X‖/Real.exp (8*A)) := by
      rw [div_eq_mul_inv,← Real.exp_neg,mul_comm _ (Real.exp (-(8*A))),←mul_assoc,
        ←Real.exp_add,←mul_assoc,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [Shot.factor,if_neg hu]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

theorem tight_clips {σ : ℝ}
    (hN : 64 ≤ N) (ha : N ≤ A) (hlarge : 4*N^260 ≤ Real.exp N)
    (hs : 0 ≤ σ) (hh : H ≤ N*σ) (hh' : 0 ≤ H)
    (hw : cellPrice N M ≤ N)
    (hm : d.Retention) (hsc : d.SafeCost)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hD : d.physicalReadings.D j X ≤ H)
    (hv : forward (r₀) w.2.1.2.1 X = 0 ∨ σ ≤ readingLimit A*‖forward (r₀) w.2.1.2.1 X‖)
    (hj : j < endIndex) (t : UnitTorus) (i : C₁) : d.tight_test hj X t i := by
  by_cases hu : forward (r₀) w.2.1.2.1 X = 0
  · exact d.tight_idle hj X t i hu
  exact d.tight_moment hj X t i (d.live_uncut hj t i hm hsc hhi hf hN hh')
    (tight_threshold hN ha hlarge hs hh hh' hw hD (hv.resolve_left hu) hu)

end Board
end Gauge
end Critical.Shield.Method.Vary
