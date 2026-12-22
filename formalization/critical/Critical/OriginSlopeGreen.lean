import Critical.OriginSlope

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamSlopeGreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamSlopeGreenTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Slope
open TwoLoop.Return.Difference
variable {Q : KineticMatrix} {h : ℝ} (l : Fin 4)

theorem phase_error (u : ℝ) :
    ‖Complex.exp (Complex.I*(u:ℂ)) - 1 - Complex.I*(u:ℂ)‖ ≤ 3*u^2 := by
  let z := Complex.I*(u:ℂ)
  have hz : ‖z‖^2 = u^2 := by simp [z,norm_mul,Real.norm_eq_abs]
  by_cases hu : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le hu).trans (by rw [hz];nlinarith)
  have he : ‖Complex.exp z‖ = 1 := by simp [z,Complex.norm_exp,Complex.mul_re]
  refine (norm_sub_le (Complex.exp z - 1) z).trans ?_
  have hh := norm_sub_le (Complex.exp z) 1
  rw [he,norm_one] at hh
  nlinarith only [hz,hh,hu]

theorem symbol_error (hh : 0 < h) (p : ℝ) :
    ‖Complex.I*(p:ℂ) - symbol h p‖ ≤ 3*h*p^2 := by
  rw [norm_sub_rev,symbol,
    show (h:ℂ)⁻¹*(Complex.exp (Complex.I*↑(h*p))-1)-Complex.I*(p:ℂ) =
      (h:ℂ)⁻¹*(Complex.exp (Complex.I*↑(h*p))-1-Complex.I*↑(h*p)) by
        rw [mul_sub (h:ℂ)⁻¹,Complex.ofReal_mul]
        have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        field_simp;ring,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hh.le]
  exact (mul_le_mul_of_nonneg_left (phase_error _) (by positivity : 0 ≤ h⁻¹)).trans_eq
    (by field_simp;ring)

def slope (Q : KineticMatrix) (t : ℝ) (k : I) :=
  Complex.I*(periodicFrequency 1 k l:ℂ) * (greenAt Q t k:ℂ)

theorem one_freq (hq : matrixCube Q (1/8)) (k : I) :
    (periodicFrequency 1 k l)^2 ≤ 2*matrixSymbol Q k := by
  have hs : (periodicFrequency 1 k l)^2 ≤ squareSum (periodicFrequency 1 k) :=
    Finset.single_le_sum (f:=fun i => (periodicFrequency 1 k i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ l)
  rw [matrixSymbol]
  linarith only [hs,(hq.elliptic (periodicFrequency 1 k)).1]

theorem slope_bound (hq : matrixCube Q (1/8)) (ht : 0 < t) (k : I) :
    ‖slope l Q t k‖ ≤ 2*Real.sqrt t := by
  have hx : 0 < matrixSymbol Q k := (matrixHeat Q hq).pos k
  have hc : |periodicFrequency 1 k l| ≤ 2*Real.sqrt (matrixSymbol Q k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hx.le]
    linarith only [one_freq l hq k,hx]
  have hp := cutoffGreenSymbol_pos ht hx
  rw [slope,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,greenAt,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right hc hp.le).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (GreenJet.half ht hx) (by norm_num))

theorem error_bound (hq : matrixCube Q (1/8)) (ht : 0 < t) (hh : 0 < h) (k : I) :
    ‖slope l Q t k - symbol h (periodicFrequency 1 k l) * (greenAt Q t k:ℂ)‖ ≤ 6*h := by
  have hx : 0 < matrixSymbol Q k := (matrixHeat Q hq).pos k
  have hp := cutoffGreenSymbol_pos ht hx
  rw [slope,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,greenAt,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (symbol_error hh _) hp.le).trans ?_
  rw [mul_assoc]
  have hh' := mul_le_mul_of_nonneg_right (one_freq l hq k) hp.le
  rw [mul_assoc] at hh'
  have hv := hh'.trans (mul_le_mul_of_nonneg_left (GreenJet.charge t hx) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 3*h)).trans_eq (by ring)

def kernel (Q : KineticMatrix) (hq : matrixCube Q (1/8)) (t : ℝ) (ht : 0 < t) : Op :=
  torusFourierMultiplier (L:=1) (slope l Q t) (show 0 ≤ 2*Real.sqrt t by positivity)
    (slope_bound l hq ht)

theorem kernel_bound (hq : matrixCube Q (1/8)) (ht : 0 < t) :
    ‖kernel l Q hq t ht‖ ≤ 2*Real.sqrt t :=
  torusFourierMultiplier_norm_le _ _ _

theorem kernel_error (hq : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hq)
    (hh : 0 < h) (f : H) :
    ‖kernel l Q hq y.S y.positive f - change l h (y.a.shortGreen y.s f)‖ ≤
      6*h*‖f‖ := by
  let c (k : I) := slope l Q y.S k - symbol h (periodicFrequency 1 k l) * (greenAt Q y.S k:ℂ)
  let T := torusFourierMultiplier (L:=1) c (show 0 ≤ 6*h by positivity) (error_bound l hq y.positive hh)
  have he : kernel l Q hq y.S y.positive f - change l h (y.a.shortGreen y.s f) = T f := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hs := translated_short y hq hy f k
    rw [zero_add] at hs
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply,kernel,torusFourierMultiplier_repr,repr,hs]
    unfold T
    rw [torusFourierMultiplier_repr]
    unfold c
    rw [sub_mul,mul_assoc]
  rw [he]
  exact (T.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le _ _ _) (norm_nonneg _))

end Slope

end Residual
end Critical.Trajectory.FirstContact.Outer

