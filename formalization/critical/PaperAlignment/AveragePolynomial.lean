import PaperAlignment.OperatorAverage

noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) {a σ : ℝ} {W : UnitTorusOperator}

def avgConstant (δ : ℝ) :=
  16 * (4*(2*(2*δ⁻¹+1)) + 32*Real.pi*Real.exp 5)

theorem polynomial_budget {δ h n g : ℝ} {p : ℕ} (hd : 0 < δ)
    (hn : 1 ≤ n) (hg : 0 < g) (hhp : h⁻¹ ≤ n^p) (hgp : g⁻¹ ≤ n^p) :
    16 * budget δ⁻¹ h n g (n^24) ≤ avgConstant δ * n^(49+p+p) := by
  have hn' := zero_lt_one.trans_le hn
  have h₁ := le_mul_of_one_le_right (show 0 ≤ 4*(2*(2*δ⁻¹+1)) by positivity)
    (one_le_pow₀ (n:=49+p+p) hn)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hhp hgp (by positivity) (by positivity))
    (show 0 ≤ 32*Real.pi*Real.exp 5 * n^49 by positivity)
  unfold avgConstant budget
  rw [div_eq_mul_inv]
  rw [pow_add,pow_add] at h₁ ⊢
  linarith only [h₁,h₂]

theorem qave_polynomial (p : ℕ) (C δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {σ g h : ℝ}, 0 < σ → (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n) →
      0 < g → g ≤ 1 → 0 < h → h ≤ 1 → h*g*δ⁻¹ ≤ 1/8 → h⁻¹ ≤ n^p → g⁻¹ ≤ n^p →
      ∀ (b : Sample Ω) (ω : Ω) (a : RealAxis.HeatSymbol)
        {P : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts P z (C*n*w) →
        Screen.Lower a (Screen.form (b.A ω)) (w^2) δ →
        Decay.Error (ref b ω a (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        ∀ W, Dissipative W σ →
        h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖generalTest b ω P g (w^2) W x‖) ≤
          avgConstant δ * n^(49+p+p) * (1 + ‖W‖ / σ) := by
  filter_upwards [qave (Ω:=Ω) C δ κ hd hk,eventually_ge_atTop 1] with n hn hn'
  intro w hl hu σ g h hs hc hg hg₁ hh hh₁ he hhp hgp b ω a P z hp hgap herr W hW
  refine (hn w hl hu hs hc hg hg₁ hh hh₁ he b ω a hp hgap herr W hW).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (polynomial_budget hd hn' hg hhp hgp) (by positivity)

end Critical.LocalAverage
