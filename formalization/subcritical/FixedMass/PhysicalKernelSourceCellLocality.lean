import FixedMass.PhysicalKernelSourceCellMoments
import FixedMass.CumulantCrudeGeometry

/-! Local oscillation of a tested physical source cell from pointwise
near-field agreement and exponential off-diagonal decay. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_abs_physicalKernelSourceCellPairing_sub_le_of_near_exp {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ρ R : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ)
      (hR : ρ ≤ R/(32*Real.pi)) (z : UnitTorus) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (ρ/2) → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ (F G : C(UnitTorus × UnitTorus, ℝ)) {M : ℝ}, 0 ≤ M →
      (∀ x y, |F (x,y)| ≤ M*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ)))) →
      (∀ x y, |G (x,y)| ≤ M*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ)))) →
      (∀ x y, dist x z ≤ R/(32*Real.pi) → dist y z ≤ R/(32*Real.pi) →
        |F (x,y)-G (x,y)| ≤ M*ρ⁻¹^6*Real.exp (-(γ*(R/ρ)))) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {w : ℝ}, 0 ≤ w →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      |(∫ p in S ×ˢ univ, ψ p*F p ∂(volume : Measure UnitTorus).prod volume) -
        (∫ p in S ×ˢ univ, ψ p*G p ∂(volume : Measure UnitTorus).prod volume)| ≤
        w*B*M*ρ^2*Real.exp (-((γ/(128*Real.pi))*(R/ρ))) := by
  obtain ⟨C,hC,hKernel⟩ := exists_integral_physicalNonlinearWeight_le
  let A := (1+(16+1)/(γ/2))^16
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨2*A*C,by positivity,?_⟩
  intro ρ R _ hρ hR z S hS hSball hSVolume F G M hM hF hG hNear ψ w hw hψ
  let d := R/(64*Real.pi)
  have hd : ρ/2 ≤ d := by
    have h := div_le_div_of_nonneg_right hR (show (0:ℝ) ≤ 2 by norm_num)
    exact h.trans_eq (by dsimp only [d]; field_simp [Real.pi_ne_zero] <;> ring_nf <;> simp)
  have hd₀ := (show 0 ≤ ρ/2 by positivity).trans hd
  have hd' : d+d = R/(32*Real.pi) := by dsimp only [d]; field_simp [Real.pi_ne_zero] <;> ring
  have hRd : d ≤ R := by
    have hR₀ : 0 ≤ R := by
      have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hρ.le.trans hR)
      simpa only [zero_mul] using h
    have hπ : 1 ≤ 64*Real.pi := by linarith only [Real.two_le_pi]
    exact (div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right hR₀ hπ)
  let a := Real.exp (-((γ/(128*Real.pi))*(R/ρ)))
  have ha : a = Real.exp (-(γ/2*(d/ρ))) := by
    dsimp only [a,d]
    congr 1
    field_simp [hρ.ne',Real.pi_ne_zero] <;> ring_nf <;> simp
  have hPoint (x y : UnitTorus) (hx : x ∈ S) :
      |F (x,y)-G (x,y)| ≤ 2*M*ρ⁻¹^6*a*Real.exp (-(γ/2*(dist x y/ρ))) := by
    have hx' := (Metric.mem_closedBall.1 (hSball hx)).trans hd
    rw [ha]
    by_cases h : dist x y ≤ d
    · have hy : dist y z ≤ R/(32*Real.pi) := by
        rw [dist_comm x y] at h
        rw [← hd']
        exact (dist_triangle y x z).trans (add_le_add h hx')
      have hxx : dist x z ≤ R/(32*Real.pi) := by
        rw [← hd']
        exact hx'.trans (le_add_of_nonneg_right hd₀)
      refine (hNear x y hxx hy).trans ?_
      calc
        _ ≤ 2*M*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) := by
          nlinarith only [show 0 ≤ M*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) by positivity]
        _ ≤ 2*M*ρ⁻¹^6*Real.exp (-(γ/2*(d/ρ)) + -(γ/2*(dist x y/ρ))) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have h₀ := div_le_div_of_nonneg_right h hρ.le
          have h₁ := div_le_div_of_nonneg_right hRd hρ.le
          nlinarith only [mul_le_mul_of_nonneg_left h₀ hγ.le,mul_le_mul_of_nonneg_left h₁ hγ.le]
        _ = _ := by rw [Real.exp_add]; ring
    · have h' : d ≤ dist x y := le_of_not_ge h
      refine ((abs_sub _ _).trans (add_le_add (hF x y) (hG x y))).trans ?_
      calc
        _ = (2*M*ρ⁻¹^6)*Real.exp (-(γ*(dist x y/ρ))) := by ring
        _ ≤ (2*M*ρ⁻¹^6)*Real.exp (-(γ/2*(d/ρ)) + -(γ/2*(dist x y/ρ))) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have h₀ := div_le_div_of_nonneg_right h' hρ.le
          nlinarith only [mul_le_mul_of_nonneg_left h₀ hγ.le]
        _ = _ := by rw [Real.exp_add]; ring
  have hPoly (x y : UnitTorus) :
      Real.exp (-(γ/2*(dist x y/ρ))) ≤ A*physicalNonlinearWeight ρ (dist x y) := by
    let s := dist x y/ρ
    unfold physicalNonlinearWeight
    change Real.exp (-(γ/2*s)) ≤ A*((1+s)^16)⁻¹
    have hs : 0 ≤ s := div_nonneg dist_nonneg hρ.le
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left (one_add_pow_le_scaled_exp (half_pos hγ) hs 16)
      (Real.exp_nonneg (-(γ/2*s)))
    refine (show Real.exp (-(γ/2*s))*(1+s)^16 ≤ Real.exp (-(γ/2*s))*(A*Real.exp (γ/2*s)) by
      simpa only [A,Nat.cast_ofNat] using h).trans_eq ?_
    calc
      _ = A*(Real.exp (γ/2*s)*Real.exp (-(γ/2*s))) := by ring
      _ = A := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let u (p : UnitTorus × UnitTorus) := ψ p*F p
  let v (p : UnitTorus × UnitTorus) := ψ p*G p
  let H (p : UnitTorus × UnitTorus) := physicalNonlinearWeight ρ (dist p.1 p.2)
  have hu : Integrable u ν := (ψ.continuous.mul F.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hv : Integrable v ν := (ψ.continuous.mul G.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hH : Integrable H ν := (continuous_physicalNonlinearWeight_dist hρ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let b := w*2*M*ρ⁻¹^6*a*A
  have hb : 0 ≤ b := by dsimp only [b,a]; positivity
  have hDom : ∀ᵐ p ∂ν.restrict (S ×ˢ univ), ‖u p-v p‖ ≤ b*H p := by
    filter_upwards [ae_restrict_mem (hS.prod MeasurableSet.univ)] with p hp
    dsimp only [u,v]
    rw [← mul_sub,norm_mul,Real.norm_eq_abs (F p-G p)]
    refine (mul_le_mul (hψ p.1 hp.1 p.2) (hPoint p.1 p.2 hp.1) (abs_nonneg _) hw).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hPoly p.1 p.2) (show 0 ≤ w*(2*M*ρ⁻¹^6*a) by
      dsimp only [a]; positivity)).trans_eq (by dsimp only [b,H]; ring)
  change |(∫ p in S ×ˢ univ, u p ∂ν)-(∫ p in S ×ˢ univ, v p ∂ν)| ≤ _
  rw [← integral_sub hu.integrableOn hv.integrableOn,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hu.sub hv).integrableOn.norm (hH.integrableOn.const_mul b) hDom).trans ?_)
  rw [integral_const_mul,← Measure.restrict_prod_eq_prod_univ]
  have hH' : Integrable H (((volume : Measure UnitTorus).restrict S).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hH.integrableOn
  rw [integral_prod H hH']
  have hVol : (∫ x in S, ∫ y, H (x,y)) ≤ ∫ _ in S, C*ρ^4 :=
    integral_mono hH'.integral_prod_left (integrable_const _) (hKernel hρ)
  rw [setIntegral_const, smul_eq_mul] at hVol
  refine (mul_le_mul_of_nonneg_left (hVol.trans
    (mul_le_mul_of_nonneg_right hSVolume (by positivity))) hb).trans_eq ?_
  dsimp only [a,b]
  field_simp [hρ.ne'] <;> ring

end FixedMass
