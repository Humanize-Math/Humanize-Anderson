import FixedMass.PhysicalInitialRoughTail

/-! Quantitative local envelopes for the actual clamped Gaussian
multiplier at the microscopic radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem UnitTorusMollifier.exists_clampedInitialLocalEnvelope_tail (φ : UnitTorusMollifier)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {Bclamp ε strength counterterm : ℝ}
      (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε), 0 ≤ strength → ε*(2*(φ.radius+3)) < 1 →
      ∀ (x : UnitTorus) {u : ℝ}, 1 ≤ u →
      let r := c*ε
      let β := coupling strength ε+r^2*|counterterm|
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      P {ω | ∃ z, B*β*u*Real.exp (γ*(dist z x/r)) < r^2*|U.value (ω,z)|} ≤
        ENNReal.ofReal (C*Real.exp (-(u^2))) := by
  obtain ⟨C,hC,hTail⟩ := exists_microscopicNoise_exponentialEnvelope_tail hγ hc.le
  obtain ⟨Lip,hLip,hLip₁⟩ := φ.exists_lipschitz_bound
  let M := 66*physicalNoiseScale φ.radius φ.bound Lip
  have hφB := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (physicalNoiseScale_pos φ.radius_nonneg hφB hLip).le
  let B := 1+c^2*M
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,C,hB,hC,?_⟩
  intro Ω _ P W Bclamp ε strength counterterm hBclamp hε hStrength hClear x u hu r β U
  let ξ (z : UnitTorus) (ω : Ω) := (φ.sample W ε ω z).re
  have hξCont (ω : Ω) : Continuous (fun z => ξ z ω) := Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hξTest (z : UnitTorus) : ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε φ.radius_nonneg
      φ.smooth.continuous.measurable φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae W hε z] with ω hω
    simpa only [ξ,Complex.ofReal_re] using congrArg Complex.re hω
  have hr : 0 < r := mul_pos hc hε
  let g := coupling strength ε
  have hg : 0 ≤ g := div_nonneg hStrength (Real.sqrt_nonneg _)
  let a := g*(M/ε^2*u)+|counterterm|
  let Bad := {ω | ∃ z, (M/ε^2*u)*Real.exp (γ*(dist z x/r)) < |ξ z ω|}
  have hBad : P Bad ≤ ENNReal.ofReal (C*Real.exp (-(u^2))) := by
    have h := hTail hε φ.radius_nonneg hφB hLip hClear hr le_rfl x W φ.smooth.continuous.measurable
      φ.support φ.bounded hLip₁ ξ hξCont hξTest u hu
    have hM' : (66*(physicalNoiseScale φ.radius φ.bound Lip/ε^2)) = M/ε^2 := by dsimp only [M]; ring
    simpa only [hM',Bad] using h
  have hSize : r^2*a ≤ B*β*u := by
    have hId : r^2*a = c^2*M*g*u+r^2*|counterterm| := by dsimp only [r,a]; field_simp [hε.ne']; ring
    rw [hId]
    calc
      _ ≤ c^2*M*g*u+(r^2*|counterterm|)*u := add_le_add_left (le_mul_of_one_le_right (by positivity) hu) _
      _ ≤ _ := by
        have hNon : 0 ≤ (g+(c^2*M)*(r^2*|counterterm|))*u := by positivity
        change _ ≤ (1+c^2*M)*(g+r^2*|counterterm|)*u
        nlinarith only [hNon]
  refine (measure_mono ?_).trans hBad
  rintro ω ⟨z,hz⟩
  by_contra hb
  have hBound : |ξ z ω| ≤ (M/ε^2*u)*Real.exp (γ*(dist z x/r)) := le_of_not_gt (fun h => hb ⟨z,h⟩)
  have hOne : 1 ≤ Real.exp (γ*(dist z x/r)) := Real.one_le_exp (by positivity)
  have hLocal : |U.value (ω,z)| ≤ a*Real.exp (γ*(dist z x/r)) := by
    change |(clampedPotential Bclamp strength ε (φ.sample W ε ω) z).re-counterterm| ≤ _
    refine (abs_sub _ _).trans ((add_le_add_right (abs_clampedPotential_re_le hBclamp strength _ z) _).trans ?_)
    change |g*ξ z ω|+|counterterm| ≤ _
    rw [abs_mul,abs_of_nonneg hg]
    calc
      _ ≤ g*((M/ε^2*u)*Real.exp (γ*(dist z x/r))) + |counterterm| * Real.exp (γ*(dist z x/r)) :=
        add_le_add (mul_le_mul_of_nonneg_left hBound hg) (le_mul_of_one_le_right (abs_nonneg _) hOne)
      _ = _ := by dsimp only [a]; ring
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left hLocal (sq_nonneg r)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hSize (Real.exp_nonneg _)))) hz

end FixedMass
