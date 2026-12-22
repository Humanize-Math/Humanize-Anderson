import Critical.AnnulusFreeRareDawn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareApartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareApartSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareApartBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareApartVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem active_price {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S Q : Set α} {F : α → ℂ}
    (hs : MeasurableSet S) (hq : MeasurableSet Q)
    (hn : 2 ≤ N) (hh : 0 ≤ H)
    (hbad : 2*μ.real (S \ Q) ≤ Real.exp (-A/80))
    (hfast : 2*Real.exp (-(63/(128*80)*A))*H ≤ N^(-80:ℝ)*H)
    (hu : Capped (μ.restrict Q) 128 F (N^(-90:ℝ)*H))
    (hv : Capped (μ.restrict (S \ Q)) 128 F (N^(-15:ℝ)*H)) :
    Capped (μ.restrict S) 128 F (2*(N^(-15:ℝ)*H)) ∧
      Capped (μ.restrict S) 2 F (N^(-80:ℝ)*H) := by
  obtain ⟨U,hU,hu⟩ := hu
  obtain ⟨V,hV,hv⟩ := hv
  have hn' : 1 ≤ N := by linarith
  have hn₀ : 0 < N := by linarith
  have hQ := hs.diff hq
  have hx : ∀ᵐ z ∂μ.restrict S, ‖F z‖ ≤ Q.indicator U z + (S \ Q).indicator V z := by
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae ((ae_restrict_iff' hq).mp hu),
      ae_restrict_of_ae ((ae_restrict_iff' hQ).mp hv)] with z hz hz₁ hz₂
    by_cases h : z ∈ Q
    · rw [Set.indicator_of_mem h,Set.indicator_of_not_mem
        (show z ∉ S \ Q from fun h' => h'.2 h),add_zero]
      exact hz₁ h
    · rw [Set.indicator_of_not_mem h,Set.indicator_of_mem (show z ∈ S \ Q from ⟨hz,h⟩),zero_add]
      exact hz₂ ⟨hz,h⟩
  have h₁ := hU.indicator hq
  constructor
  · have hb := h₁.add (hV.indicator hQ) (by decide)
    refine ⟨_,(hb.mono ?_).mono_measure Measure.restrict_le_self,hx⟩
    rw [two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)) hh) le_rfl
  have hb : μ.real (S \ Q) ≤ Real.exp (-A/80) := by
    linarith only [hbad,measureReal_nonneg (μ:=μ) (s:=S \ Q)]
  have he := ((hV.indicator hQ).shorten (by decide : 2 ≤ 128) (by decide) (S \ Q)).indicator hQ
  rw [Set.indicator_indicator,inter_self] at he
  have ht := (h₁.limit (by decide : 2 ≤ 128)).add he (by decide)
  refine ⟨_,(ht.mono ?_).mono_measure Measure.restrict_le_self,hx⟩
  have hpow : 2*(N^(-90:ℝ)*H) ≤ N^(-80:ℝ)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_) hh
    rw [←Real.rpow_one N,←Real.rpow_mul hn₀.le,←Real.rpow_add hn₀,Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have he' := Real.rpow_le_rpow measureReal_nonneg hb (by norm_num : (0:ℝ) ≤ 1/(2:ℕ)-1/(128:ℕ))
  rw [←Real.exp_mul] at he'
  have hstep : N^(-15:ℝ)*H*(μ.real (S \ Q))^(1/(2:ℕ)-1/(128:ℕ):ℝ) ≤
      Real.exp (-(63/(128*80)*A))*H := by
    rw [mul_right_comm _ H]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num))).trans (he'.trans_eq ?_)) hh
    congr 1
    norm_num
    ring
  linarith only [hpow,hfast,hstep]

end Board
end Gauge
end Critical.Shield.Method.Vary
