import PaperAlignment.CommonInsert

/-! The positive smoothing width can be chosen below 1/100. The mass
term in D is removed from the heat so its Fourier symbol at zero is one. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open RealAxis RealAxis.HeatSymbol

namespace MatrixSmoothing
variable {σ S : ℝ} (a : HeatSymbol)

def peel (σ S : ℝ) := σ*S/4

theorem peel_pos (hσ : 0 < σ) (hS : 0 < S) : 0 < peel σ S :=
  div_pos (mul_pos hσ hS) (by norm_num)

def multiplier (σ S : ℝ) (k : Grid 4) :=
  Real.exp (peel σ S*frequency k-σ*S*a.ω k) / cutoffGreenSymbol S (a.ω k)

theorem symbol_bound (hσ : 0 < σ) (hu : σ ≤ 1) (hS : 0 < S) (k : Grid 4) :
    ‖(multiplier a σ S k : ℂ)‖ ≤ (peel σ S)⁻¹ := by
  let t := peel σ S
  have ht := peel_pos hσ hS
  have h₀ := a.pos k
  have h₁ := cutoffGreenSymbol_pos hS h₀
  have h₂ := cutoffGreenSymbol_pos ht h₀
  have h₃ : cutoffGreenSymbol t (a.ω k) ≤ cutoffGreenSymbol S (a.ω k) := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ h₀.le
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ h₀.le
    unfold t peel
    linarith only [mul_le_of_le_one_left hS.le hu,hS]
  have he : peel σ S*frequency k-σ*S*a.ω k ≤ -t*a.ω k := by
    have hl : 1+frequency k ≤ 2*a.ω k := a.lower k
    unfold t peel
    linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hσ hS).le,
      mul_pos (mul_pos hσ hS) h₀,mul_pos hσ hS]
  rw [Complex.norm_real,multiplier,Real.norm_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) h₁.le).trans ?_
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le h₂ h₃).trans ?_
  change freeHeatSymbol t (a.ω k) / _ ≤ _
  refine le_trans (b := correctionSymbol t (a.ω k)) ?_ (correctionSymbol_le_inv_time ht h₀)
  exact (div_eq_iff h₂.ne').mpr (by rw [mul_comm,cutoffGreenSymbol_mul_correctionSymbol ht h₀]) |>.le

variable (hσ : 0 < σ) (hu : σ ≤ 1) (hS : 0 < S)

def reserve : UnitTorusOperator := torusFourierMultiplier _ (inv_nonneg.mpr (peel_pos hσ hS).le)
  (symbol_bound a hσ hu hS)

def leg (x : UnitTorus) :=
  (Real.exp (σ*S):ℂ) • reserve a hσ hu hS (physicalHeatVector (L := 1) (peel_pos hσ hS) x)

def heatConstant (σ : ℝ) :=
  16*Real.exp 1*exists_physicalHeatVector_norm_le_inverse.choose/σ^2

theorem leg_bound (hs : S ≤ 1) (x : UnitTorus) :
    ‖leg a hσ hu hS x‖ ≤ heatConstant σ/S^2 := by
  have ht := peel_pos hσ hS
  have h := (mul_le_of_le_one_left hS.le hu).trans hs
  have hh : peel σ S ≤ 1 := by unfold peel; linarith only [h]
  have hm := exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hh x
  have hr : ‖reserve a hσ hu hS‖ ≤ (peel σ S)⁻¹ := torusFourierMultiplier_norm_le _ _ _
  rw [leg,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul (Real.exp_le_exp.mpr h) (((reserve a hσ hu hS).le_opNorm _).trans
    (mul_le_mul hr hm (norm_nonneg _) (inv_nonneg.mpr ht.le))) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
  unfold heatConstant peel
  field_simp
  ring

end MatrixSmoothing
end Critical.Shield.Reset
