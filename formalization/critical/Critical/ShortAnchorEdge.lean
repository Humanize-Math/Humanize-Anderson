import Critical.ShortAnchorAverage
import Critical.ShortProfileNorm

/-! On one translated pair we can use the L² bound for the test rather
than the sup norm on both endpoints. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


def EdgeEnvelope (B : ℝ) :=
  ∀ {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box),
    ‖preProfile hw h₁ z‖ ≤ B ∧ ∀ x, ‖probe hw z x‖ ≤ B/w^2

private theorem tail_contract (w : ℝ) (z : Record.Box) (f : UnitTorusL2) :
    ‖tailHeat w z f‖ ≤ ‖f‖ := by
  refine ((tailHeat w z).le_opNorm f).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (torusFourierMultiplier_norm_le _ _ _)

theorem edge_envelope : ∃ B, 0 ≤ B ∧ EdgeEnvelope B := by
  obtain ⟨H,hH,h⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨max (Real.exp 1 * Real.sqrt traceC) (16*H),by positivity,?_⟩
  intro w hw h₁ z
  refine ⟨(preProfile_bound hw h₁ z).trans (le_max_left _ _),fun x => ?_⟩
  have ht : smoothingTime w ≤ 1 := by unfold smoothingTime; nlinarith
  refine (tail_contract w z _).trans ((h (smoothing_pos hw) ht x).trans ?_)
  rw [smoothingTime,inv_div,← mul_div_assoc,mul_comm H]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

namespace EdgeEnvelope
variable {B : ℝ} (hb : 0 ≤ B) (h : EdgeEnvelope B)

include hb h in
theorem test (p : Ends) : ‖edgeTest hw z (f₀) p‖ ≤ B^3 / w^4 := by
  obtain ⟨hf,hp⟩ := h hw h₁ z
  rw [edgeTest,norm_smul]
  refine (mul_le_mul ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hp _) hf (norm_nonneg _) (by positivity))) (hp _) (norm_nonneg _)
      (by positivity)).trans_eq ?_
  ring

include hb h in
theorem point (p : Ends) : |edgeA hw h₁ z p| ≤ B^4 / w^4 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul (h hw h₁ z).1 (test hw h₁ z hb h p)
    (norm_nonneg _) hb).trans_eq (by ring)

private theorem inner_mass {f : UnitTorusL2} (hf : ‖f‖ ≤ B) :
    (∫ x, ‖⟪probe hw z x,f⟫_ℂ‖^2 ∂ν₀) ≤ B^2 := by
  have ht : ‖heatStep hw (tailHeat w z f)‖ ≤ ‖tailHeat w z f‖ :=
    ((heatStep hw).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _)
    (ht.trans ((tail_contract w z f).trans hf)) 2)
  rw [← spatial_sq]
  exact integral_congr_ae ((probe_inner hw z f).mono fun _ he => by simp only [he])

include h in
theorem pinned : Average (edgeA hw h₁ z) (B^2) := by
  have hc : Continuous (edgeA hw h₁ z) :=
    Complex.continuous_re.comp (continuous_const.inner (edgeTest_continuous hw z (f₀)))
  refine ⟨hc,fun p => ?_⟩
  let L (x : UnitTorus) := ‖⟪probe hw z x,f₀⟫_ℂ‖
  have hL : Continuous L := ((probe_continuous hw z).inner continuous_const).norm
  have hi (a : UnitTorus) : Integrable (fun x => L (x+a)^2) (ν₀) :=
    ((hL.comp (continuous_id.add continuous_const)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (a : UnitTorus) : (∫ x, L (x+a)^2 ∂ν₀) ≤ B^2 := by
    refine le_trans ?_ (inner_mass hw z (h hw h₁ z).1)
    exact le_of_eq (integral_add_right_eq_self (fun x => L x ^ 2) a)
  have hA : Integrable (fun x => |edgeA hw h₁ z (along x p)|) (ν₀) := by
    have hh : Continuous (fun x => along x p) :=
      (continuous_id.add continuous_const).prodMk (continuous_id.add continuous_const)
    exact (hc.comp hh).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hA (((hi p.1).add (hi p.2)).div_const 2) ?_).trans ?_
  · intro x
    change |(⟪f₀,⟪probe hw z (x+p.2),f₀⟫_ℂ • probe hw z (x+p.1)⟫_ℂ).re| ≤
      (L (x+p.1)^2 + L (x+p.2)^2) / 2
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [inner_smul_right,norm_mul,norm_inner_symm (f₀)]
    change L (x+p.2)*L (x+p.1) ≤ _
    nlinarith [sq_nonneg (L (x+p.1)-L (x+p.2))]
  · rw [integral_div]
    simp only [Pi.add_apply,integral_add (hi p.1) (hi p.2)]
    linarith [he p.1,he p.2]

end EdgeEnvelope
end Critical.ShortTest.ShortAt
