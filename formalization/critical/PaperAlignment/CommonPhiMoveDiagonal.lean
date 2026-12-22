import PaperAlignment.CommonPhiMoveMean
import Critical.StayStationary

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem shifted_mode (z : UnitTorus) (k : Grid 4) :
    torusTranslationIsometry z (torusOperatorMode 1 k) =
      conj (torusOperatorModeFn 1 k z) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [Stay.repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]
open Gauge.Shot (channel channel_norm channel_apply)

def StationaryMean (U : UnitTorusOperator) : Prop :=
  ∀ y v, U (torusTranslationIsometry y v) = torusTranslationIsometry y (U v)

variable {U : UnitTorusOperator}

theorem StationaryMean.off_diagonal (hm : StationaryMean U) {l k : Grid 4} (hl : l ≠ k) :
    channel l k U = 0 := by
  have hn : ∃ z : UnitTorus, torusOperatorModeFn 1 l z ≠ torusOperatorModeFn 1 k z := by
    by_contra! hh
    apply hl
    apply (torusOperatorMode_orthonormal 1).linearIndependent.injective
    apply Lp.ext
    filter_upwards [torusOperatorMode_coe (L := 1) k,torusOperatorMode_coe (L := 1) l]
      with z hk hl'
    rw [hk,hl',hh]
  obtain ⟨z,hz⟩ := hn
  have he := congrArg (fun v => (torusOperatorFourierBasis 1).repr v l)
    (hm z (torusOperatorMode 1 k))
  dsimp only at he
  rw [Stay.repr_shift,shifted_mode,map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm] at he
  have h₀ := (mul_eq_mul_left_iff.mp he).resolve_left (fun h =>
    hz (by simpa only [starRingEnd_self_apply] using congrArg conj h.symm))
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at h₀
  exact h₀

theorem StationaryMean.symbol (hm : StationaryMean U) :
    U = torusFourierMultiplier (L:=1) (fun k => channel k k U)
      (norm_nonneg U) (fun k => channel_norm k k U) := by
  let e := torusOperatorFourierBasis 1
  let V := torusFourierMultiplier (L:=1) (fun k => channel k k U)
    (norm_nonneg U) (fun k => channel_norm k k U)
  have he (k : Grid 4) : U (e k) = V (e k) := by
    apply e.repr.injective
    ext l
    unfold V e
    rw [torusFourierMultiplier_repr,HilbertBasis.repr_self,lp.coeFn_single,
      Pi.single_apply,HilbertBasis.repr_apply_apply,
      torusOperatorFourierBasis_apply,torusOperatorFourierBasis_apply]
    by_cases h : l = k
    · subst l
      rw [if_pos rfl,mul_one]
      rfl
    rw [if_neg h,mul_zero]
    exact hm.off_diagonal h
  change U = V
  ext f : 1
  apply ((e.hasSum_repr f).mapL U).unique
  convert (e.hasSum_repr f).mapL V using 1
  funext k
  simp only [map_smul,he]

theorem StationaryMean.coefficient (hm : StationaryMean U) (v : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (U v) k =
      channel k k U * (torusOperatorFourierBasis 1).repr v k := by
  conv_lhs => rw [hm.symbol,torusFourierMultiplier_repr]

variable [StandardBorelSpace Ω]

theorem stationary_moments (hm : MovingProbes m) :
    StationaryMean (h.faceMean hj.le (arcEnd a j)) ∧ StationaryMean (h.faceSecond hj) :=
  ⟨h.mean_shift hj hm,h.second_shift hj hm⟩

end PhiPlane
end Critical.Shield.Prescribed
