import PaperAlignment.CommonPhiLaw
import Critical.GapEvolution

/-! Spectral detection with exactly the same anisotropic heat matrix
in the gap and in the averaging step. The two numerical scale tests
of the isotropic proof are retained. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiSpectralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

open Screen Stay.Source
open scoped ENNReal
variable {s δ : ℝ} (hG : matrixCube G (1/8))

private theorem diagonal_sum {u v : UnitTorusL2} {b : Grid 4 → ℝ}
    (hv : ∀ k, (torusOperatorFourierBasis 1).repr v k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) :
    HasSum (fun k : Grid 4 => b k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪v,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e v k,e u k⟫_ℂ)
      ⟪e v,e u⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map v u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e v k,e u k⟫_ℂ).re
  rw [show e v k = (b k : ℂ) • e u k from hv k,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))
private theorem parseval (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr u k‖^2) (‖u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((torusOperatorFourierBasis 1).repr u)


theorem positive_repr (hσ : 0 < σ) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (heatAt G hG σ u) k =
      (freeHeatSymbol σ (matrixSymbol G k):ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [heatAt,torusFourierMultiplier_repr,max_eq_right hσ.le]

theorem see_low (hs : 0 < s) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : 128*σ ≤ δ*s)
    (u : UnitTorusL2) :
    s*(⟪corr (matrixHeat G hG) s u,u⟫_ℂ).re ≤ δ/4*‖u‖^2 + 2*‖heatAt G hG σ u‖^2 := by
  refine hasSum_le (fun k => ?_) ((corr_sum (matrixHeat G hG) hs u).mul_left s)
    (((parseval u).mul_left (δ/4)).add ((parseval (heatAt G hG σ u)).mul_left 2))
  have hx : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have hh := see_low_symbol hx (by linarith : matrixSymbol G k ≤ 2*matrixSymbol G k) hs hδ hσ hσ'
  simp only [positive_repr hG hσ,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,mul_pow,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem heat_lower (hσ : 0 < σ) (u : UnitTorusDomain) :
    ‖(u : UnitTorusL2)‖^2 - 3*σ*(⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re ≤
      ‖heatAt G hG σ u‖^2 := by
  have hh := diagonal_sum (bareDomainOperator_repr 1 u)
  refine hasSum_le (fun k => ?_) ((parseval u).sub (hh.mul_left (3*σ)))
    (parseval (heatAt G hG σ u))
  have hk : 1 - 3*σ*massiveFrequency 1 k ≤ freeHeatSymbol σ (matrixSymbol G k)^2 := by
    rw [freeHeatSymbol,sq,← Real.exp_add]
    linarith only [Real.add_one_le_exp (-σ*matrixSymbol G k + -σ*matrixSymbol G k),
      mul_le_mul_of_nonneg_left (hG.upper k) hσ.le]
  simp only [positive_repr hG hσ,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,mul_pow,← mul_assoc]
  simpa only [sub_mul,one_mul] using mul_le_mul_of_nonneg_right hk
    (sq_nonneg ‖(torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k‖)

theorem heat_micro {q L : ℝ} (hσ : 0 < σ) (u : UnitTorusDomain)
    (h₀ : 1/2*(⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re - L*‖(u : UnitTorusL2)‖^2 ≤ q)
    (h₁ : q ≤ 5*δ/t * ‖(u : UnitTorusL2)‖^2) (h₂ : 8*σ*(5*δ/t+L) ≤ 1) :
    ‖(u : UnitTorusL2)‖^2/4 ≤ ‖heatAt G hG σ u‖^2 := by
  apply le_trans _ (heat_lower hG hσ u)
  linarith only [mul_le_mul_of_nonneg_left (h₀.trans h₁) hσ.le,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖(u : UnitTorusL2)‖),
    sq_nonneg ‖(u : UnitTorusL2)‖]

#print axioms see_low
#print axioms heat_micro
end Critical.Shield.Prescribed.Phi
