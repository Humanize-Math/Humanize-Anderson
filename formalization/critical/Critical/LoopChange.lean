import Critical.LoopVariation
import Critical.LoopUnit

/-! Chain rule at fixed return time. The sign corresponds to increasing
minus the logarithm of the mollification radius. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes

def transformChange (m : UnitTorusMollifier) (ξ : X) :=
  ∫ x, velocity m x • spatialCharacter ξ x

theorem transform_derivative (ξ : X) :
    HasDerivAt (fun h => transform m (Real.exp (-h) • ξ)) (transformChange m ξ) 0 := by
  have hh (t : ℝ) (x : X) : m.φ x • spatialCharacter ξ (t • x) = twisted m (t • ξ) x := by
    rw [twisted,Complex.real_smul]
    congr 1
    unfold spatialCharacter
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply,smul_eq_mul]
      push_cast
      ring
  have h := variation m (F := spatialCharacter ξ) (by unfold spatialCharacter;fun_prop)
  simp_rw [hh] at h
  exact h

theorem real_transform (ξ : X) : ((transform m ξ).re : ℂ) = transform m ξ := by
  have hh := congrArg Complex.im (transform_conj m ξ)
  rw [Complex.conj_im] at hh
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

theorem real_spectrum (ξ : X) : spectrum m ξ = (transform m ξ).re ^ 2 := by
  rw [spectrum,← real_transform m ξ,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def flow (m : UnitTorusMollifier) (ξ : X) :=
  2 * (transform m ξ).re * (transformChange m ξ).re

theorem spectrum_derivative (ξ : X) :
    HasDerivAt (fun h => spectrum m (Real.exp (-h) • ξ)) (flow m ξ) 0 := by
  simp_rw [real_spectrum]
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (transform_derivative m ξ)
  simpa [Function.comp_def,flow] using hr.pow 2

def change (m : UnitTorusMollifier) (ε : ℝ) (k : Grid 4) :=
  flow m (ε • periodicFrequency 1 k)

def jet (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (k : Grid 4) :=
  2*(2*covariance m ε k+1)*change m ε k*cutoffGreenSymbol τ (matrixSymbol Q k)^2

theorem change_derivative (ε : ℝ) (k : Grid 4) :
    HasDerivAt (fun h => covariance m (ε * Real.exp (-h)) k) (change m ε k) 0 := by
  simpa only [smul_smul,mul_comm (Real.exp _),covariance] using
    spectrum_derivative m (ε • periodicFrequency 1 k)

theorem jet_derivative (ε τ : ℝ) (Q : KineticMatrix) (k : Grid 4) :
    HasDerivAt (fun h => lattice m (ε * Real.exp (-h)) τ Q k) (jet m ε τ Q k) 0 := by
  have hh := change_derivative m ε k
  convert (((hh.pow 2).add hh).const_mul 2).mul_const
    (cutoffGreenSymbol τ (matrixSymbol Q k)^2) using 1
  simp only [jet,neg_zero,Real.exp_zero,mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem flow_blend (ξ : X) :
    2*(2*spectrum m ξ+1)*flow m ξ = 4*(transformChange (blend m) ξ).re := by
  have hp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (transform_derivative (blend m) ξ)
  have hc := spectrum_derivative m ξ
  have hd := ((hc.pow 2).add hc).div_const 2
  simp only [Function.comp_def,Complex.reCLM_apply,blend_formula,Complex.ofReal_re] at hp
  have he := hd.unique hp
  simp at he
  linarith only [he]

end Critical.TwoLoop.Return
