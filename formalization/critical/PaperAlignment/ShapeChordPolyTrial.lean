import PaperAlignment.ShapeChordPolyDiff
import PaperAlignment.ShapeChordPolyField

/-! Pair the derivative of the shape trial with the original cubic
observations through a common affine representative of their noise. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot
local instance chordPolyTrialOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Set RealAxis.HeatSymbol Shield.Alarm.Mass
open Critical.Shape (sample_segment shapeNoise)
open TwoLoop.Return.FinitePart
open Critical.Shield.Method.Vary.ShapeGauges
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  (g c a : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {Q : KineticMatrix}
  (hQ : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hQ)
local notation "μ" => (P : Measure Ω)
local notation "k₀" => y.a.shortGreen y.s
local notation "ρ" => segment φ ψ t ht
local notation "d₀" => freeNoise (ρ) W i g
local notation "d₁" => freeNoise φ W i g
local notation "d₂" => freeNoise ψ W i g
local notation "series₀" => Critical.Shield.Method.Vary.ShapeGauges.Six.series φ ψ W i hQ y.S g
  (c-t*(a/y.S)) (a/y.S)

include hy in
theorem field_polynomial {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂μ, Six.eval ((series₀) z) s =
      shapePolynomial (ρ) φ ψ W i y g c a (s-t) z := by
  have hk : Shield.Alarm.Mass.green (matrixHeat Q hQ) y.S = y.a.shortGreen y.s := by
    rw [← hy,Shield.Alarm.Mass.green,Contact.S,time,Real.sqrt_sq (Real.exp_pos _).le,
      Real.log_exp,neg_neg]
  filter_upwards [Six.coupled φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S) hs,
    sample_segment φ ψ i.positive hs W,sample_segment φ ψ i.positive ht W] with z hz hs' ht'
  have hu : freeNoise (Mixing.along φ ψ s) W i g z =
      (d₀) z+(s-t) • ((d₂) z-(d₁) z) := by
    rw [Mixing.along_eq φ ψ hs,freeNoise,freeNoise,freeNoise,freeNoise,hs',ht',shapeNoise,shapeNoise]
    rw [← smul_sub,smul_comm (s-t),← smul_add]
    congr 1
    simp only [← torusMultiplicationCLM_apply,← Complex.coe_smul,map_add,map_smul,map_sub,
      Complex.ofReal_sub,sub_smul]
    abel
  have hm : massDrift (c-t*(a/y.S)+s*(a/y.S)) =
      massDrift c + (s-t) • massDot y.S a := by
    rw [massDrift,massDrift,massDot,real_scale,← mul_smul,← add_smul,
      ← Complex.ofReal_mul,← Complex.ofReal_add]
    congr 2
    ring
  have he := poly_probe (Mixing.along φ ψ s) W i 0 hQ y.positive g
    (c-t*(a/y.S)+s*(a/y.S)) z
  dsimp only at he
  rw [hk,hu,hm] at he
  rw [← hz]
  exact he.symm

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end