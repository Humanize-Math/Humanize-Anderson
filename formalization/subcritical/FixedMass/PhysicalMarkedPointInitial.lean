import FixedMass.PhysicalMarkedInitialMoments
import FixedMass.PhysicalMarkedPointResmoothing
import FixedMass.PhysicalMarkedCenteredLp

/-! The centered initial marked kernel, observed at any larger radius,
is controlled by the microscopic coupling and counterterm. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_eLpNorm_physicalMarkedPointInitial_centered (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm r : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 → c*ε ≤ r → r ≤ 1/2 →
      2*Real.pi*(c*ε) ≤ 1 → 2*(α*(c*ε)^2) ≤ 1 →
      ∀ (x y : UnitTorus) {p : ℕ}, 0 < p →
      let ρ := c*ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (ρ^2) hm (pow_pos (mul_pos hc hε) 2)
      let hOut := mul_pos hα (sq_pos_of_pos hr)
      let X ω := r^4*(physicalHeatSmoothedKernel hOut (effectiveMarked K (U.operator ω)) (x,y)).re
      let a := coupling strength ε+ρ^2*|counterterm|
      eLpNorm (centeredKernelStatistic P X) p P ≤ ENNReal.ofReal (C*(a+a^2)*(p:ℝ)) := by
  obtain ⟨A,γ,hA,hγ,hMom⟩ := φ.exists_initialPhysicalMarkedKernel_eLpNorm hm hδ hδsmall hα hc
  obtain ⟨D,hD,hRes⟩ := exists_integral_abs_physicalHeatSmoothedKernel_markedScale_resmooth_pow_le hα hα' hγ
  refine ⟨2*(D*A),by positivity,?_⟩
  intro Ω _ P _ W B ε strength counterterm r hB hε hr hStr hε₁ hClear hSize hTerm hρr hrHalf hπ hTime x y p hp
    ρ U K hOut X a
  have hρ : 0 < ρ := mul_pos hc hε
  have hρ₁ : ρ ≤ 1 := hρr.trans (hrHalf.trans (by norm_num))
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  have ha : 0 ≤ a := add_nonneg (div_nonneg hStr.le (Real.sqrt_nonneg _)) (by positivity)
  let V (ω : Ω) := effectiveMarked K (U.operator ω)-1
  have hV (f : UnitTorusL2) : Measurable (fun ω => V ω f) := by
    change Measurable (fun ω => effectiveMarked K (U.operator ω) f-f)
    exact ((U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).snd.fst).sub_const _
  let b (k : ℕ) := A*(a+a^2)*(k:ℝ)
  have hb (k : ℕ) : 0 ≤ b k := by dsimp only [b]; positivity
  have hLocal (k : ℕ) (hk : 0 < k) (u v : UnitTorus) :
      Integrable (fun ω => |ρ^4*(physicalHeatSmoothedKernel ht (V ω) (u,v)).re|^k) P ∧
        (∫ ω,|ρ^4*(physicalHeatSmoothedKernel ht (V ω) (u,v)).re|^k ∂P) ≤ (b k*Real.exp (-γ*(dist u v/ρ)))^k := by
    let F (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (u,v)
    let G (ω : Ω) := ρ^4*(F ω).re
    have hF : Measurable F := measurable_kernelPair (A := V) hV (physicalHeatVector ht u) (physicalHeatVector ht v)
    have hG : Measurable G := (Complex.continuous_re.measurable.comp hF).const_mul _
    have hNorm : eLpNorm G k P ≤ ENNReal.ofReal (b k*Real.exp (-γ*(dist u v/ρ))) := by
      have h := hMom W hB hε hStr hε₁ hClear hSize hTerm hρ₁ hπ hTime u v k hk
      change eLpNorm F k P ≤ ENNReal.ofReal (A*ρ⁻¹^4*(a+a^2)*(k:ℝ)*Real.exp (-(γ*(dist u v/ρ)))) at h
      have hRe : eLpNorm (fun ω => (F ω).re) k P ≤ eLpNorm F k P :=
        eLpNorm_mono_nnnorm (fun ω => by exact_mod_cast (show ‖(F ω).re‖ ≤ ‖F ω‖ by
          simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (F ω)))
      change eLpNorm (ρ^4 • (fun ω => (F ω).re)) k P ≤ _
      rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (pow_nonneg hρ.le 4)]
      refine (mul_le_mul_left' (hRe.trans h) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg hρ.le 4)]
      congr 1
      rw [neg_mul]
      dsimp only [b]
      field_simp [hρ.ne'] <;> ring
    have hMem : MemLp G k P := ⟨hG.aestronglyMeasurable,hNorm.trans_lt ENNReal.ofReal_lt_top⟩
    have hI : Integrable (fun ω => |G ω|^k) P := by
      simpa only [ENNReal.toReal_natCast, Real.rpow_natCast,Real.norm_eq_abs] using
        hMem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top _)
    have hNorm' : eLpNorm (fun ω => |G ω|) k P ≤ ENNReal.ofReal (b k*Real.exp (-γ*(dist u v/ρ))) := by
      simpa only [← Real.norm_eq_abs,eLpNorm_norm] using hNorm
    exact ⟨hI,(eLpNorm_nonneg_nat_le_iff P (fun ω => abs_nonneg (G ω))
      (mul_nonneg (hb k) (Real.exp_nonneg _)) hk hI).1 hNorm'⟩
  let Y (ω : Ω) := r^4*(physicalHeatSmoothedKernel hOut (V ω) (x,y)).re
  have hY : Measurable Y := (Complex.continuous_re.measurable.comp
    (measurable_kernelPair (A := V) hV (physicalHeatVector hOut x) (physicalHeatVector hOut y))).const_mul _
  have hM (k : ℕ) (hk : 0 < k) : Integrable (fun ω => |Y ω|^k) P ∧
      (∫ ω,|Y ω|^k ∂P) ≤ (D*b k)^k := hRes P hr hρ hρr hrHalf V hV (hb k) hk (hLocal k hk) x y
  have hb₁ : b 1 ≤ b p := mul_le_mul_of_nonneg_left (by exact_mod_cast hp : ((1:ℕ):ℝ) ≤ (p:ℝ))
    (mul_nonneg hA.le (by positivity))
  have hMean : (∫ ω,|Y ω| ∂P) ≤ D*b p :=
    (by simpa only [pow_one] using (hM 1 zero_lt_one).2 : _ ≤ D*b 1).trans (mul_le_mul_of_nonneg_left hb₁ hD)
  have h := eLpNorm_centeredKernelStatistic_le_of_integral_moments hY (mul_nonneg hD (hb p))
    (by simpa only [pow_one] using (hM 1 zero_lt_one).1) hMean hp (hM p hp).1 (hM p hp).2
  let z := r^4*(physicalHeatSmoothedKernel hOut 1 (x,y)).re
  have hE (ω : Ω) : Y ω = X ω-z := by
    dsimp only [Y,V,X,z]
    rw [physicalHeatSmoothedKernel_sub_operator,Complex.sub_re,mul_sub]
  have hYI : Integrable Y P := (integrable_norm_iff hY.aestronglyMeasurable).1
    (by simpa only [Real.norm_eq_abs,pow_one] using (hM 1 zero_lt_one).1)
  have hEY : X = fun ω => Y ω+z := funext fun ω => by rw [hE]; ring
  have hC : centeredKernelStatistic P X = centeredKernelStatistic P Y := by
    rw [hEY]
    funext ω
    dsimp only [centeredKernelStatistic]
    rw [integral_add hYI (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    ring
  rw [hC]
  exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [b]; ring))

end FixedMass
