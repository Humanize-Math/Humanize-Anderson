import PaperAlignment.CommonPhiRadiusCost
import PaperAlignment.CommonPhiInitialIntegral

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalPositiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Gauge.Shot (channel)
variable {κ C η : ℝ}



open Micro
local notation "f₀" => Mass.unitVector

theorem difference_positive (j : ℕ) :
    (h.phase j z - h.phase 0 z).IsPositive := by
  let V := h.phase j z - h.phase 0 z
  apply (ContinuousLinearMap.isPositive_iff_complex V).mpr
  intro u
  change ((⟪V u,u⟫_ℂ).re:ℂ) = ⟪V u,u⟫_ℂ ∧ 0 ≤ (⟪V u,u⟫_ℂ).re
  constructor
  · have hs : ⟪V u,u⟫_ℂ = ⟪u,V u⟫_ℂ := by
      unfold V phase
      rw [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,
        (h.stage j).symm,(h.stage 0).symm]
    apply Complex.conj_eq_iff_re.mp
    rw [inner_conj_symm]
    exact hs.symm
  · unfold V
    rw [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]
    exact sub_nonneg.mpr (h.price_ge_start z j u)

theorem difference_size (hj : j ≤ a.grid.k) :
    ‖h.phase j z f₀‖^2 ≤
      2*‖h.phase 0 z f₀‖^2 +
      4*(q.setup.potential/a.startTime)*readMode (h.phase j z - h.phase 0 z) := by
  let V := h.phase j z - h.phase 0 z
  have hv : ‖V‖ ≤ 2*(q.setup.potential/a.startTime) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.allowed.phiBounded hₐ hj z)
      (h.allowed.phiBounded hₐ (Nat.zero_le _) z))
  have hread : readMode V = Micro.price V f₀ := (unit_price V).symm
  have hs : ‖V f₀‖^2 ≤ ‖V‖*readMode V := by
    rw [hread]
    exact Modes.square_bound (h.difference_positive z j) f₀
  have he : 0 ≤ readMode V := by
    rw [hread,Micro.price]
    unfold V
    rw [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]
    exact sub_nonneg.mpr (h.price_ge_start z j _)
  have hc : ‖h.phase j z f₀‖ ≤ ‖h.phase 0 z f₀‖ + ‖V f₀‖ := by
    have hh : h.phase j z f₀ = h.phase 0 z f₀ + V f₀ := by
      unfold V
      rw [ContinuousLinearMap.sub_apply]
      abel
    exact (congrArg norm hh).trans_le (norm_add_le _ _)
  have hx := hs.trans (mul_le_mul_of_nonneg_right hv he)
  change _ ≤ _ + _ * readMode V
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hc 2,hx,
    sq_nonneg (‖h.phase 0 z f₀‖ - ‖V f₀‖)]

end PhiPlane
end Critical.Shield.Prescribed
