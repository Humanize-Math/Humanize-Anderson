import PaperAlignment.CommonPhiMoveDiagonal

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveGraphFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel channel_norm channel_apply)
variable {U : UnitTorusOperator}

theorem StationaryMean.graph {η C : ℝ} (hm : StationaryMean U) (hη : 0 < η) (hC : 0 ≤ C)
    (hs : ∀ k, ‖channel k k U - channel 0 0 U‖ ≤ η+C*massiveFrequency 1 k)
    (v : UnitTorusDomain) :
    ‖U v - channel 0 0 U • (v:UnitTorusL2)‖ ≤
      η*‖(v:UnitTorusL2)‖ + C*‖bareDomainOperator 1 v‖ := by
  let d (k) := η+C*massiveFrequency 1 k
  have hd (k) : 0 < d k :=
    add_pos_of_pos_of_nonneg hη (mul_nonneg hC (massiveFrequency_pos zero_lt_one k).le)
  let r (k) := (channel k k U - channel 0 0 U) / (d k:ℂ)
  have hr (k) : ‖r k‖ ≤ 1 := by
    unfold r
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hd k).le,div_le_one (hd k)]
    exact hs k
  let T := torusFourierMultiplier (L:=1) r zero_le_one hr
  have he : U v - channel 0 0 U • (v:UnitTorusL2) =
      T ((η:ℂ) • (v:UnitTorusL2) + (C:ℂ) • bareDomainOperator 1 v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply,hm.coefficient,map_smul,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,← sub_mul,torusFourierMultiplier_repr,map_add,lp.coeFn_add,Pi.add_apply,
      map_smul,map_smul,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,bareDomainOperator_repr,← mul_assoc,← add_mul]
    rw [← Complex.ofReal_mul,← Complex.ofReal_add]
    change _ = r k * ((d k:ℂ)*_)
    unfold r
    rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hd k).ne')]
  rw [he]
  refine (T.le_of_opNorm_le (torusFourierMultiplier_norm_le _ _ _) _).trans ?_
  rw [one_mul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hη.le,Real.norm_of_nonneg hC]

theorem StationaryMean.entry {η C : ℝ} (hm : StationaryMean U) (hη : 0 < η) (hC : 0 ≤ C)
    (hs : ∀ k, ‖channel k k U - channel 0 0 U‖ ≤ η+C*massiveFrequency 1 k)
    (v : UnitTorusDomain) :
    Annular.entry v U - (channel 0 0 U).re*‖(v:UnitTorusL2)‖^2 ≤
      ‖(v:UnitTorusL2)‖*(η*‖(v:UnitTorusL2)‖ + C*‖bareDomainOperator 1 v‖) := by
  let u := (v:UnitTorusL2)
  have he : Annular.entry v U - (channel 0 0 U).re*‖u‖^2 =
      (⟪u,U v - channel 0 0 U • u⟫_ℂ).re := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      Complex.sub_re]
    change _ = _ - (channel 0 0 U * (‖u‖:ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.re_mul_ofReal]
    rfl
  rw [he]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hm.graph hη hC hs v) (norm_nonneg _)))

end PhiPlane
end Critical.Shield.Prescribed
