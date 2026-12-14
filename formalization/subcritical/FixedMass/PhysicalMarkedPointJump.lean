import FixedMass.PhysicalMarkedPointResmoothing
import FixedMass.PhysicalMarkedCenteredLp
import FixedMass.PhysicalMarkedJumpSourceCell
import FixedMass.PhysicalNonlinearScheduleGeometry
import FixedMass.PhysicalInitialSlotExpansion

/-! A true marked jump has exponentially small fixed moments even
after heat resmoothing to any larger observation radius. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem exists_eLpNorm_physicalMarkedLastJumpPoint_centered
    {m δ α B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
      {L r : ℝ}, 1 ≤ L → ∀ (hr : 0 < r), r ≤ 1/2 →
      let ρ := (q (Fin.last n)).radius
      let hρ := (q (Fin.last n)).radius_pos
      (q (Fin.last n)).width = B*ρ → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      ρ ≤ r → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          ω x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₁.operator ω)) →
      ∀ (x y : UnitTorus) {p : ℕ}, 0 < p →
      let hOut := mul_pos hα (sq_pos_of_pos hr)
      let X ω := r^4*(physicalMarkedLastJumpKernel hm hρ hOut U₀ U₁ ((x,y),ω)).re
      eLpNorm (centeredKernelStatistic μ X) p μ ≤
        ENNReal.ofReal (C*Real.exp (-((min (d/2) 1)*L/(p:ℝ)))) := by
  obtain ⟨A,γ,hA,hγ,hMom⟩ := exists_integral_norm_physicalHeatSmoothedKernel_lastJump_pow_le_exp hm hδ hα hB hd
  obtain ⟨D,hD,hRes⟩ := exists_integral_abs_physicalHeatSmoothedKernel_markedScale_resmooth_pow_le hα hα' hγ
  refine ⟨2*(D*A),by positivity,?_⟩
  intro Ω _ P _ n U q L r hL hr hrHalf ρ hρ hWidth hSmall hΔ hρr hπ hTime hRare μ U₀ U₁ hGap₀ hGap₁
    x y p hp hOut X
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hρHalf : ρ ≤ 1/2 := hρr.trans hrHalf
  have hρ' : 0 < ρ := hρ
  have hRad : ρ*Real.exp 0 = ρ := by rw [Real.exp_zero,mul_one]
  obtain ⟨N,hN,hNlo,hNhi,_⟩ := exists_nonlinear_interval_grid (a := 0) (b := 0) hρ' hα.le le_rfl
    (by simpa only [sub_self] using Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/3))
    (by simpa only [hRad] using hρHalf) (by simpa only [hRad] using hπ) (by simpa only [hRad] using hTime)
  rw [hRad] at hNlo hNhi
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let J (S : ScreeningPotentialSection (Ω × (Fin (n+1) → UnitTorusCandidate))) ω := effectiveMarked K (S.operator ω)
  let V (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) := J U₁ ω-J U₀ ω
  have hJ (S : ScreeningPotentialSection (Ω × (Fin (n+1) → UnitTorusCandidate))) (f : UnitTorusL2) :
      Measurable (fun ω => J S ω f) := (S.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).snd.fst
  have hV (f : UnitTorusL2) : Measurable (fun ω => V ω f) := (hJ U₁ f).sub (hJ U₀ f)
  let a := min (d/2) 1
  have ha : 0 < a := lt_min (half_pos hd) zero_lt_one
  let e (k : ℕ) := Real.exp (-(a*L/(k:ℝ)))
  have hLocal (k : ℕ) (hk : 0 < k) (u v : UnitTorus) :
      Integrable (fun ω => |ρ^4*(physicalHeatSmoothedKernel ht (V ω) (u,v)).re|^k) μ ∧
        (∫ ω,|ρ^4*(physicalHeatSmoothedKernel ht (V ω) (u,v)).re|^k ∂μ) ≤
          (A*e k*Real.exp (-γ*(dist u v/ρ)))^k := by
    obtain ⟨hI,hLe⟩ := (hMom P hN U q hL hWidth hSmall hΔ (hρHalf.trans (by norm_num)) hπ hTime
      hNlo hNhi hRare hGap₀ hGap₁ u v k hk).2
    let F (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) := physicalHeatSmoothedKernel ht (V ω) (u,v)
    have hF (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) : F ω =
        physicalHeatSmoothedKernel ht (J U₁ ω) (u,v)-physicalHeatSmoothedKernel ht (J U₀ ω) (u,v) :=
      physicalHeatSmoothedKernel_sub_operator ht (J U₁ ω) (J U₀ ω) u v
    have hFm : Measurable F := measurable_kernelPair (A := V) hV (physicalHeatVector ht u) (physicalHeatVector ht v)
    have hFI : Integrable (fun ω => ‖F ω‖^k) μ := hI.congr (.of_forall fun ω => congrArg (fun z : ℂ => ‖z‖^k) (hF ω).symm)
    have hFLe : (∫ ω,‖F ω‖^k ∂μ) ≤ (A*ρ⁻¹^4*Real.exp (-γ*(dist u v/ρ))*e k)^k := by
      simpa only [hF] using hLe
    have hPt (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :
        |ρ^4*(F ω).re|^k ≤ (ρ^4)^k*‖F ω‖^k := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hρ.le 4),mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _) (by positivity)
    have hRI : Integrable (fun ω => |ρ^4*(F ω).re|^k) μ := (hFI.const_mul ((ρ^4)^k)).mono'
      (((Complex.continuous_re.measurable.comp hFm).const_mul _).abs.pow_const k).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]; exact hPt ω)
    refine ⟨hRI,(integral_mono hRI (hFI.const_mul ((ρ^4)^k)) hPt).trans ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hFLe (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp [hρ.ne'] <;> ring
  have hMoment (k : ℕ) (hk : 0 < k) :
      Integrable (fun ω => |X ω|^k) μ ∧ (∫ ω,|X ω|^k ∂μ) ≤ (D*(A*e k))^k := by
    have h := hRes μ hr hρ hρr hrHalf V hV (mul_nonneg hA (Real.exp_nonneg _)) hk (hLocal k hk) x y
    have hEq (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :
        physicalHeatSmoothedKernel hOut (V ω) (x,y) = physicalMarkedLastJumpKernel hm hρ hOut U₀ U₁ ((x,y),ω) :=
      physicalHeatSmoothedKernel_sub_operator hOut (J U₁ ω) (J U₀ ω) x y
    simpa only [hEq] using h
  let b := D*(A*e p)
  have hb : 0 ≤ b := mul_nonneg hD (mul_nonneg hA (Real.exp_nonneg _))
  have hX : Measurable X :=
    ((Complex.continuous_re.measurable.comp ((measurable_physicalMarkedLastJumpKernel hm hρ hOut U₀ U₁).comp
      (measurable_const.prodMk measurable_id))).const_mul _)
  have h₁ := hMoment 1 zero_lt_one
  have hp₁ : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hExp : e 1 ≤ e p := Real.exp_le_exp.mpr (neg_le_neg (by
    simpa only [Nat.cast_one,div_one] using div_le_self (mul_nonneg ha.le (zero_le_one.trans hL)) hp₁))
  have hMean : (∫ ω,|X ω| ∂μ) ≤ b :=
    (by simpa only [pow_one] using h₁.2 : _ ≤ D*(A*e 1)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hA) hD)
  have h := eLpNorm_centeredKernelStatistic_le_of_integral_moments hX hb
    (by simpa only [pow_one] using h₁.1) hMean hp (hMoment p hp).1 (hMoment p hp).2
  exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [b,e,a]; ring))

end FixedMass
