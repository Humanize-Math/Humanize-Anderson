import PaperAlignment.CommonPowerLink

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerMarkedTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerMarkedTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



variable {G : KineticMatrix} {ε : ℝ}

theorem trial_leg (y : Contact (Space Ω) β) (hs : y.S ≤ 1) (z : UnitTorusL2) :
    trialSq (fullLeg y) z ≤ (4*Real.exp 1/y.S*‖z‖)^2 := by
  let L := reserve y.a zero_lt_one le_rfl y.positive
  let b := ((Real.exp (1*y.S):ℂ) • L z)
  have he : (fun x => ⟪fullLeg y x,z⟫_ℂ) =
      fun x => ⟪physicalHeatVector (peel_pos zero_lt_one y.positive) x,b⟫_ℂ := by
    funext x
    unfold fullLeg MatrixSmoothing.leg b L
    rw [inner_smul_left,Complex.conj_ofReal,reserve_symmetric,inner_smul_right]
  have h₀ : trialSq (fullLeg y) z = trialSq (physicalHeatVector
      (peel_pos zero_lt_one y.positive)) b := by
    unfold trialSq
    simp_rw [show ∀ x, ⟪fullLeg y x,z⟫_ℂ =
      ⟪physicalHeatVector (peel_pos zero_lt_one y.positive) x,b⟫_ℂ from fun x => congrFun he x]
  rw [h₀,trial_heat]
  apply pow_le_pow_left₀ (norm_nonneg _)
  let T : UnitTorusOperator := torusFourierHeat _ (peel_pos zero_lt_one y.positive).le
  refine ((T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (torusFourierHeat_norm_le _ _))).trans ?_
  have hL : ‖L‖ ≤ (peel 1 y.S)⁻¹ := torusFourierMultiplier_norm_le _ _ _
  unfold b
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
  have hS := y.positive
  refine (mul_le_mul (Real.exp_le_exp.mpr hs) ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  unfold MatrixSmoothing.peel
  field_simp
  ring

def markCost (β : ℝ) := 256 * Real.exp 1 / β

theorem marked_bound (p : Reference y) (z : Space Ω)
    (hG : matrixCube G (1/8)) (ha : y.a.ω = matrixSymbol G) (he : 0 ≤ ε)
    (hd : ∀ i j, |G i j - p.G i j| ≤ ε) (hs : y.S ≤ 1) (ht : 0 < y.S/16) :
    ProbeBound (marked p z) ht (markCost β*Real.sqrt ε) := by
  refine ⟨(y.a.shortGreen _).continuous.comp ((marker p).continuous.comp
    ((p.R z).continuous.comp (leg_cont y))),fun f => ?_⟩
  let g := marker p (y.a.shortGreen y.s f)
  have hh : trialSq (marked p z) f = trialSq (fullLeg y) (p.R z g) := by
    simp only [trialSq,marked,y.a.sym_short,marker_sym,measured_sym,g]
  rw [hh,trial_heat,←mul_pow]
  have hS := y.positive
  have hβ := y.pos
  refine (trial_leg y hs _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have hg := marker_energy p hG ha he hd ht f
  refine (mul_le_mul_of_nonneg_left (((p.R z).le_opNorm g).trans
    (mul_le_mul (p.bound z) hg (norm_nonneg _) (by positivity)))
      (by positivity : 0 ≤ 4*Real.exp 1/y.S)).trans_eq ?_
  unfold markCost
  field_simp
  ring

end Comparison
end Critical.Shield.Reset
