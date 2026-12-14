import FixedMass.PhysicalNonlinearMeshRates

/-! Scale bookkeeping for the reading radius of the actual rough square sum. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace FixedMass

def physicalRoughPolyLog (q W : ℝ) : ℝ := 1+|Real.log q|+Real.log (2+W)

theorem one_le_physicalRoughPolyLog (q : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    1 ≤ physicalRoughPolyLog q W := by
  dsimp only [physicalRoughPolyLog]
  have h := Real.log_nonneg (show 1 ≤ 2+W by linarith)
  linarith only [h,abs_nonneg (Real.log q)]

theorem physicalRoughPoly_exp_le {q W γ k : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hW : 0 ≤ W)
    (hγk : 4 ≤ γ*k) :
    Real.exp (-(γ*(k*physicalRoughPolyLog q W))) ≤ q^4/(2+W)^4 := by
  have hWall : 0 < 2+W := by linarith only [hW]
  have hlogq := Real.log_nonpos hq.le hq₁
  have hlogW := Real.log_nonneg (show 1 ≤ 2+W by linarith only [hW])
  have hExp : q^4/(2+W)^4 = Real.exp (4*Real.log q-4*Real.log (2+W)) := by
    rw [Real.exp_sub]
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hq,Real.exp_log hWall]
  rw [hExp,Real.exp_le_exp,physicalRoughPolyLog,abs_of_nonpos hlogq]
  have hq' := mul_le_mul_of_nonpos_right hγk hlogq
  have hW' := mul_le_mul_of_nonneg_right hγk hlogW
  nlinarith only [hq',hW',hγk]

theorem physicalRoughPoly_exp_sq_card_le {q W γ k B D : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (hW : 0 ≤ W) (hγk : 4 ≤ γ*k) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hCard : D ≤ (4*(W+1)/q)^4) :
    (B*Real.exp (-(γ*(k*physicalRoughPolyLog q W))))^2*D ≤ (4:ℝ)^4*B^2 := by
  have hW₀ : 0 < 2+W := by linarith only [hW]
  have hCard' : D ≤ (4*(2+W)/q)^4 :=
    hCard.trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith only) hq.le) 4)
  have hq₄ : q^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hq.le hq₁ 4
  have hW₄ : 1 ≤ (2+W)^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (show 1 ≤ 2+W by linarith only [hW]) 4
  calc
    _ ≤ (B*(q^4/(2+W)^4))^2*(4*(2+W)/q)^4 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (physicalRoughPoly_exp_le hq hq₁ hW hγk) hB) 2)
        hCard' hD (by positivity)
    _ = (4:ℝ)^4*B^2*(q^4/(2+W)^4) := by
      field_simp [hq.ne',hW₀.ne']
      ring
    _ ≤ (4:ℝ)^4*B^2*1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hW₀ 4)).2
      (by simpa only [one_mul] using hq₄.trans hW₄)) (by positivity)
    _ = _ := mul_one _

theorem eventually_physicalRoughPoly_geometry {q : ℕ → ℝ} {η W : ℝ} (hη : 0 < η) (hW : 0 ≤ W)
    (hq : Tendsto q atTop (𝓝 η)) :
    ∀ᶠ n in atTop, η/2 ≤ q n ∧ physicalRoughPolyLog (q n) W ≤ 2*physicalRoughPolyLog η W := by
  have hq' : ∀ᶠ n in atTop, η/2 < q n :=
    hq.eventually (Ioi_mem_nhds (show η/2 < η by linarith only [hη]))
  have hCont : ContinuousAt (fun q => physicalRoughPolyLog q W) η :=
    (continuousAt_const.add ((Real.continuousAt_log hη.ne').abs)).add continuousAt_const
  have hlog : ∀ᶠ n in atTop, physicalRoughPolyLog (q n) W < physicalRoughPolyLog η W+1 :=
    (hCont.tendsto.comp hq).eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [hq',hlog] with n hn hln
  exact ⟨hn.le, hln.le.trans (by linarith only [one_le_physicalRoughPolyLog η hW])⟩

theorem eventually_const_mul_exp_le {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (D P : ℝ) : ∀ᶠ n in atTop, D*Real.exp (-((P+2)*L n)) ≤ Real.exp (-((P+1)*L n)) := by
  have hD : ∀ᶠ n in atTop, D ≤ Real.exp (L n) :=
    (Real.tendsto_exp_atTop.comp hL).eventually (eventually_ge_atTop D)
  filter_upwards [hD] with n hn
  calc
    _ ≤ Real.exp (L n)*Real.exp (-((P+2)*L n)) := mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end FixedMass
