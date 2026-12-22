import Critical.TangentThirdSineForm
import Critical.OriginMatrixOperator

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SineTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SineTestTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Slope Shield.Alarm
open TwoLoop.Return.Difference
namespace Central
local notation "I" => PAM4D.Grid 4
local notation "𝓕" => HilbertBasis.repr (torusOperatorFourierBasis 1)
variable {h : ℝ} {a : UnitTorus} {R : ℝ} (l : Fin 4)

open Shield.Method.Vary.Gauge.Shot
open Trajectory.Body
variable {Q : KineticMatrix} {w s r δ : ℝ} {y : Contact Ω δ} {v : Trajectory.Body}

theorem paid {p q z x : ℝ} (hs : 0 < s) (hr : 0 < r)
    (he : h^2=s*r) (hg : 0 ≤ z) (hx : 0 ≤ x)
    (hh : x*z ≤ 1) (hm : |p-q| ≤ 256*h^2*x^2) :
    |s⁻¹*z*(p*z-s*q*(s⁻¹*z))| ≤ 256*r := by
  have ha : 0 ≤ x*z := mul_nonneg hx hg
  rw [show s⁻¹*z*(p*z-s*q*(s⁻¹*z)) = s⁻¹*z^2*(p-q) by field_simp;ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ s⁻¹*z^2)]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [he,show s⁻¹*z^2*(256*(s*r)*x^2) = 256*r*(x*z)^2 by field_simp;ring]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha hh)

def defect (G Q : KineticMatrix) (s h : ℝ) (k : I) :=
  s⁻¹*greenAt Q s k*(GreenJet.symbol G Q s k -
    s*replacement G h k*(s⁻¹*greenAt Q s k))

theorem defect_price (hv : matrixCube (v.G) 1) (hq : matrixCube Q (1/8))
    (hs : 0 < s) (hr : 0 < r) (hh : 0 < h) (he : h^2=s*r) (k : I) :
    |defect (v.G) Q s h k| ≤ 256*r := by
  have hx : 0 < matrixSymbol Q k := (matrixHeat Q hq).pos k
  exact paid hs hr he (cutoffGreenSymbol_pos hs hx).le hx.le (GreenJet.charge s hx)
    (replacement_error hv hq hh k)

theorem identity (hv : matrixCube (v.G) 1) (hq : matrixCube Q (1/8))
    (hy : y.a = matrixHeat Q hq) (hr : 0 < r) (hh : 0 < h) (he : h^2=y.S*r) :
    let M := jetFree v Q hq y.S y.positive
    let T := (y.S:ℂ) • packet (v.G) h
    ‖normalized y * (M-T*normalized y)‖ ≤ 256*r := by
  intro M T
  have he₀ := (contract y hq hy).1
  have he₁ := jetFree_translated v hq y.positive
  have hu : Translated (normalized y * (M-T*normalized y)) 0 (defect (v.G) Q y.S h) := by
    intro u k
    have h₀ (f) := he₀ f k
    have h₁ := he₁ u k
    simp only [zero_add] at h₀ h₁
    simp only [zero_add,M,T,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,h₀,map_sub,map_smul,lp.coeFn_sub,lp.coeFn_smul,
      Pi.sub_apply,Pi.smul_apply,h₁,packet_repr,smul_eq_mul,defect,Complex.ofReal_mul,
      Complex.ofReal_sub]
    ring
  exact hu.norm (by positivity) (defect_price hv hq y.positive hr hh he)

end Central

end Residual
end Critical.Trajectory.FirstContact.Outer
