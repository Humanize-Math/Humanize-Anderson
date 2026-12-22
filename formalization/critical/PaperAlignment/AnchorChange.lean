import PaperAlignment.AnchorTransport

/-! The mean, scalar kinetic reading, and covariance all come from the same
operator derivative. The centering is performed with the original law. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Trajectory.FirstContact Shield.Method.Vary.Gauge.Shot
local notation "Op" => UnitTorusOperator
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
  (P : Measure Ω) (D E : Ω → Op)

def realTest (f : UnitTorusL2) : Op →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (test f f))

theorem baseWave_eq (ω : Ω) :
    (baseWave a ω : ℂ) = realTest (inverseWave a 0) (a.G ω) -
      realTest (inverseWave a 0) (a.a.shortGreen a.s) := by
  have he : a.G ω - a.a.shortGreen a.s =
      a.a.shortGreen a.s * a.field ω * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse ω) (a.screened_add ω)
  rw [← map_sub,he]
  change _ = (((⟪inverseWave a 0,
    (a.a.shortGreen a.s * a.field ω * a.a.shortGreen a.s) (inverseWave a 0)⟫_ℂ).re):ℂ)
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← a.a.sym_short,
    inverseWave,a.frozen_free.inverse_apply]
  rfl

def balanced : Prop :=
  ∀ (L : Op →L[ℝ] ℂ) (b : ℂ),
    let Q ω := L (D ω - E ω)
    let J ω := (L (a.G ω) + b) * Q ω
    (Integrable Q P ∧ ∫ ω, Q ω ∂P = 0) ∧ (Integrable J P ∧ ∫ ω, J ω ∂P = 0)

variable {a P D E}
theorem balanced.mean (h : balanced a P D E) (L : Op →L[ℝ] ℂ) :
    (∫ ω, L (D ω) ∂P) = ∫ ω, L (E ω) ∂P := by
  have hh := (h L 0).1
  simp only [map_sub] at hh
  exact mean_of_centered_change (f:=fun ω => L (D ω)) (g:=fun ω => L (E ω)) hh.1 hh.2

theorem balanced.symbol (h : balanced a P D E) :
    fourierMean a P D = fourierMean a P E := by
  funext k
  let L := realTest (inverseWave a k)
  apply Complex.ofReal_injective
  rw [fourierMean,fourierMean,← integral_complex_ofReal,← integral_complex_ofReal]
  exact h.mean L

theorem balanced.cov (h : balanced a P D E) :
    covariance a P D = covariance a P E := by
  let L := realTest (inverseWave a 0)
  let m := ∫ ξ, baseWave a ξ ∂P
  let c := fourierMean a P E 0
  let b := -L (a.a.shortGreen a.s) - (m:ℂ)
  let F (A : Ω → Op) ω := ((baseWave a ω - m) * (wave a A 0 ω - c) : ℝ)
  have e : (fun ω => (L (a.G ω) + b)*L (D ω - E ω)) =
      (fun ω => (F D ω:ℂ)) - (fun ω => (F E ω:ℂ)) := by
    funext ω
    have hu (A : Ω → Op) : (wave a A 0 ω : ℂ) = L (A ω) := rfl
    simp only [F,Pi.sub_apply,Complex.ofReal_mul,Complex.ofReal_sub,hu,baseWave_eq,map_sub,b]
    dsimp only [L]
    ring
  have hh := (h L b).2
  rw [e] at hh
  unfold covariance
  rw [h.symbol]
  congr 1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  exact mean_of_centered_change (f:=fun ω => (F D ω:ℂ)) (g:=fun ω => (F E ω:ℂ)) hh.1 hh.2

theorem balanced.first [HeatRatio] (h : balanced a P D E) (r : ℝ) :
    firstExpense a P D r = firstExpense a P E r := by
  have he : meanKernel a P D = meanKernel a P E := by
    funext p
    exact h.mean (test (ratioSource a p.1) (ratioSource a p.2))
  rw [firstExpense,firstExpense,h.symbol,he]

end Critical.Tangent.Anchored
end
