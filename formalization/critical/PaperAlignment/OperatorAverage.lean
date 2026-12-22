import PaperAlignment.OperatorCompare

noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) {a σ : ℝ} {W : UnitTorusOperator}

theorem general_cont (ha : 0 < a) (hs : 0 < σ) (hW : Dissipative W σ) :
    Continuous (general b ω P a W) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hi := general_spec b ω P x ha hs hW
  have he (y : ℝ) :
      general b ω P a W y - general b ω P a W x =
        general b ω P a W y * (shift P a x - shift P a y) * general b ω P a W x := by
    refine inverse_step (general_spec b ω P y ha hs hW).1 hi.1 ?_
    intro u
    change (base b ω 0 u + shift P a x u) + W u =
      ((base b ω 0 u + shift P a y u) + W u) + (shift P a x - shift P a y) u
    rw [ContinuousLinearMap.sub_apply]; abel
  have ht : Continuous (fun y : ℝ => σ⁻¹ * ‖shift P a x - shift P a y‖ * σ⁻¹) := by
    unfold shift
    fun_prop
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hl := ht.tendsto x
  simp only [sub_self,norm_zero,mul_zero,zero_mul] at hl
  refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) hl
  rw [he]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ hi.2 (norm_nonneg _) (by positivity))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (general_spec b ω P y ha hs hW).2 (norm_nonneg _))

def generalTest (g t : ℝ) (W : UnitTorusOperator) (x : ℝ) :=
  t⁻¹ • (P * general b ω P (g/t) W x * P.adjoint)

theorem generalTest_cont {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (hs : 0 < σ)
    (hW : Dissipative W σ) : Continuous (generalTest b ω P g t W) :=
  continuous_const.smul ((continuous_const.mul
    (general_cont b ω P (div_pos hg ht) hs hW)).mul continuous_const)

theorem qave (C δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-3*n) ≤ w → w ≤ 1 →
      ∀ {σ g h : ℝ}, 0 < σ → (w^2)⁻¹*σ⁻¹ ≤ Real.exp (5*n) →
      0 < g → g ≤ 1 → 0 < h → h ≤ 1 → h*g*δ⁻¹ ≤ 1/8 →
      ∀ (b : Sample Ω) (ω : Ω) (a : RealAxis.HeatSymbol)
        {P : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts P z (C*n*w) →
        Screen.Lower a (Screen.form (b.A ω)) (w^2) δ →
        Decay.Error (ref b ω a (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        ∀ W, Dissipative W σ →
        h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖generalTest b ω P g (w^2) W x‖) ≤
          16 * (1 + ‖W‖ / σ) * budget δ⁻¹ h n g (n^24) := by
  filter_upwards [local_average (Ω:=Ω) C δ κ hd hk] with n hn
  intro w hl hu σ g h hs hc hg hg₁ hh hh₁ he b ω a P z hp hgap herr W hW
  let τ := σ + ‖W‖
  have hst : σ ≤ τ := le_add_of_nonneg_right (norm_nonneg _)
  have hw : ‖W‖ ≤ τ := le_add_of_nonneg_left hs.le
  have ht := hs.trans_le hst
  have htw := sq_pos_of_pos ((Real.exp_pos _).trans_le hl)
  have hτ := (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs hst)
    (inv_nonneg.mpr htw.le))
  simp only [one_div] at hτ
  have hm := hn w hl hu ht (hτ.trans hc) hg hg₁ hh hh₁ he b ω a hp hgap herr
  let B := 16 * (τ/σ)
  have hb : 0 ≤ B := by unfold B; positivity
  have hq (x : ℝ) : ‖generalTest b ω P g (w^2) W x‖ ≤
      B * ‖test b ω P g (w^2) τ x‖ := by
    rw [generalTest,test,← Complex.coe_smul,← Complex.coe_smul,
      norm_smul (↑((w^2)⁻¹:ℝ) : ℂ) (P * general b ω P (g/w^2) W x * P.adjoint),
      norm_smul (↑((w^2)⁻¹:ℝ) : ℂ) (Q b ω P (g/w^2) τ x),mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (compressed_comparison b ω P x
      (div_pos hg htw) hs hW hst hw) (norm_nonneg _)
  have h₁ := (generalTest_cont b ω P hg htw hs hW).norm.integrableOn_Icc (μ := (volume : Measure ℝ)) (a:=0) (b:=h)
  have h₂ := (test_continuous b ω P hg htw ht).norm.integrableOn_Icc (μ := (volume : Measure ℝ)) (a:=0) (b:=h)
  have hi := integral_mono h₁ (h₂.const_mul B) hq
  rw [integral_const_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hh.le)).trans ?_
  rw [mul_left_comm _ B, show 16 * (1 + ‖W‖ / σ) = B by
    unfold B τ; rw [add_div,div_self hs.ne']]
  exact mul_le_mul_of_nonneg_left hm hb

end Critical.LocalAverage
