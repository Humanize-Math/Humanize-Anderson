import PaperAlignment.UnitDamping

noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {b c : Sample Ω} {ω : Ω}
  {P E W : UnitTorusOperator} {σ a t C K g x r v : ℝ}
  {M H : Hamiltonian} {χ : Cut}

/-- The measured local resolvent in units of d, with r=d² and v²=t/r. -/
def localQ (b : Sample Ω) (ω : Ω) (P : UnitTorusOperator) (g t r : ℝ)
    (W : UnitTorusOperator) (x : ℝ) :=
  (t/r)⁻¹ • (P * scaled b ω P g t r W x * P.adjoint)

theorem localQ_eq (hr : 0 < r) (ht : 0 < t) :
    localQ b ω P g t r W x = generalTest b ω P g t (pull r W) x := by
  have he : pull r (general b ω P (g/t) (pull r W) x) =
      r⁻¹ • general b ω P (g/t) (pull r W) x := by
    rw [pull,Complex.coe_smul]
  rw [localQ,scaled,he,mul_smul_comm,smul_mul_assoc,smul_smul,generalTest,
    show (t/r)⁻¹*r⁻¹ = t⁻¹ by field_simp;ring]

theorem averaged (p : ℕ) (C δ κ : ℝ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ w : ℝ, Real.exp (-2*n) ≤ w → w ≤ 1 →
      ∀ r : ℝ, w^2 ≤ r → r ≤ 1 →
      ∀ {σ g h : ℝ}, Real.exp (-n) ≤ σ → 0 < g → g ≤ 1 → 0 < h → h ≤ 1 →
      h*g*δ⁻¹ ≤ 1/8 → h⁻¹ ≤ n^p → g⁻¹ ≤ n^p →
      ∀ (b : Sample Ω) (ω : Ω) (a : RealAxis.HeatSymbol)
        {P : UnitTorusOperator} {z : UnitTorus}, Cube.Restricts P z (C*n*w) →
        Screen.Lower a (Screen.form (b.A ω)) (w^2) δ →
        Decay.Error (ref b ω a (w^2)) (Decay.radial z w κ) (δ/2/w^2) →
        ∀ W, Dissipative W σ →
        h⁻¹*(∫ x in Set.Icc (0:ℝ) h, ‖localQ b ω P g (w^2) r W x‖) ≤
          avgConstant δ * n^(49+p+p) * (1 + ‖W‖ / σ) := by
  filter_upwards [qave_polynomial (Ω:=Ω) p C δ κ hd hk,eventually_ge_atTop (0:ℝ)]
    with n hn hn' w hw hw' r hl hr σ g h hσ hg hg' hh hh' hgδ hhp hgp b ω a P z hp hgap herr W hW
  have hs := (Real.exp_pos _).trans_le hσ
  have hw₀ := (Real.exp_pos _).trans_le hw
  have h₀ := (sq_pos_of_pos hw₀).trans_le hl
  have ht : (w^2)⁻¹*(σ/r)⁻¹ ≤ Real.exp (5*n) := by
    have hc : Real.exp (-5*n) ≤ w^2*(σ/r) := by
      rw [show -5*n = (-2*n + -2*n) + -n by ring,Real.exp_add,Real.exp_add,← sq]
      exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hw 2)
        (hσ.trans (le_div_iff₀ h₀ |>.mpr (mul_le_of_le_one_right hs.le hr)))
        (Real.exp_pos _).le (sq_nonneg _)
    rw [← mul_inv]
    rw [← one_div]
    refine (one_div_le_one_div_of_le (Real.exp_pos _) hc).trans_eq ?_
    rw [one_div,← Real.exp_neg,show -(-5*n) = 5*n by ring]
  have hlow := (Real.exp_le_exp.mpr (by linarith only [hn'] : -3*n ≤ -2*n)).trans hw
  simp_rw [localQ_eq h₀ (sq_pos_of_pos hw₀)]
  have he := hn w hlow hw' (div_pos hs h₀) ht hg hg' hh hh' hgδ hhp hgp
    b ω a hp hgap herr _ (pull_dissipative h₀ hW)
  exact he.trans_eq (congrArg (fun z => avgConstant δ * n^(49+p+p) * z) (pull_loss h₀ hs))

end Critical.Collar.Units
