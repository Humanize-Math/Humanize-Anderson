import FixedMass.PhysicalNonlinearLatePointTail
import FixedMass.PhysicalLatePointMeanPropagation

/-! First moments of the actual nonlinear flow and last marked insertion
give the late contribution to the ordinary pointwise mean. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
theorem exists_integral_abs_physicalOrdinaryStageJumpPoint_le
    {m δ α B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (i : Fin n)
      {L R θ r₀ v : ℝ}, 1 ≤ L → 0 < R → ∀ (hr₀ : 0 < r₀),
      let u := physicalStagePrefix q i
      let b := u (Fin.last i.val)
      let ρ := b.radius
      cutoffTime r₀ v = (q i).radius^2 →
      b.width = B*ρ → b.width ≤ 8 → 0 < b.delta →
      R/2 ≤ ρ → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ∀ (hOut : α*ρ^2 ≤ θ),
      (∀ x, physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
        {ω | screeningEnergy m hm b (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) ω x <
          5*b.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let ν := physicalScreeningProductLaw P L u
      let U₀ := physicalScreeningPrefixSection m hm U u
      let U₁ := physicalScreeningOnProduct m hm U u
      (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm b.radius_pos δ (U₀.operator ω)) →
      (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm b.radius_pos δ (U₁.operator ω)) →
      ∀ (x y : UnitTorus),
      let hθ : 0 < θ := (mul_pos hα (sq_pos_of_pos b.radius_pos)).trans_le hOut
      let V (j : Fin (n+1)) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
        R^6*(physicalHeatSmoothedKernel hθ
          (effectivePotential (cutoffGreenLog m hm r₀ v)
            (physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ j.isLt) ω)) (x,y)).re
      (∫ ω, |V i.succ ω - V i.castSucc ω| ∂μ) ≤ C/L := by
  obtain ⟨C,hC,h⟩ := exists_integral_abs_physicalOrdinaryLastJumpPoint_pow_le hm hδ hα hB hd
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ n U q i L R θ r₀ v hL hR hr₀ u b ρ hv hWidth hSmall hΔ hρR hHalf hπ hTime hOut hRare
    μ ν U₀ U₁ hGap₀ hGap₁ x y hθ V
  let Q := physicalOrdinaryLastJumpKernel hm b.radius_pos hθ U₀ U₁
  let X (ω : Ω × (Fin (i.val+1) → UnitTorusCandidate)) := R^6*(Q ((x,y),ω)).re
  have hP := (h P U u hL hR hWidth hSmall hΔ hρR hHalf hπ hTime hOut hRare hGap₀ hGap₁ x y 1 Nat.one_pos)
  let g : (Ω × (Fin n → UnitTorusCandidate)) → (Ω × (Fin (i.val+1) → UnitTorusCandidate)) :=
    screeningPrefixView i.isLt
  have hg := measurePreserving_screeningPrefixView P L i.isLt q
  have hEq : (fun ω ↦ V i.succ ω - V i.castSucc ω) = X ∘ g :=
    funext (fun ω ↦ (physicalOrdinaryStageJumpPoint_eq_operator hm hr₀ hθ U q i v R x y hv ω).symm)
  dsimp only at hP
  simp only [Nat.cast_one,one_pow,pow_one,mul_one] at hP
  simp_rw [show ∀ ω, V i.succ ω - V i.castSucc ω = X (g ω) from congrFun hEq]
  change (∫ ω, |X (g ω)| ∂μ) ≤ _
  have hI : AEStronglyMeasurable (fun ω ↦ |X ω|) ν := hP.1.aestronglyMeasurable
  rw [← integral_map hg.measurable.aemeasurable (show AEStronglyMeasurable (fun ω ↦ |X ω|) (Measure.map g μ)
    from hg.map_eq.symm ▸ hI),hg.map_eq]
  exact hP.2

set_option maxHeartbeats 2600000 in
theorem exists_abs_physicalNonlinearLatePoint_mean_le
    {m δ α c A z₁ B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ℓ n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
      {L r₀ R θ z₀ : ℝ}, 1 ≤ L → 0 ≤ z₀ → z₀ ≤ z₁ →
      ∀ (hr₀ : 0 < r₀) (hθ : 0 < θ), 0 < R →
      ∀ (a b : Fin (n+1) → ℝ), Monotone a → (∀ i : Fin n, b i.castSucc = a i.succ) →
      (∀ i, a i ≤ b i ∧ b i-a i ≤ 1) →
      (∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q (Fin.natAdd ℓ i)).radius^2) →
      let μ := physicalScreeningProductLaw P L q
      let U' := physicalScreeningSuffixSection m hm U q
      (∀ i : Fin (n+1), ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (a i))) δ ((U' i).operator p)) →
      (∀ i : Fin (n+1), ∀ᵐ p ∂μ, ∀ v ∈ Icc (a i) (b i),
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i).operator p)) →
      (∀ (i : Fin (n+1)) (v : ℝ), v ∈ Ioc (a i) (b i) → let ρ := r₀*Real.exp v;
        R/2 ≤ ρ ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 ∧ α*ρ^2 ≤ θ) →
      (∀ (i : Fin (n+1)) (v : ℝ), v ∈ Ioc (a i) (b i) →
        ∀ (x : UnitTorus) (t : ℝ), t ∈ Icc z₀ z₁ →
          μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos v))))
            (r₀*Real.exp v) t (ordinaryEffectivePath hm r₀ (U' i).operator v) x)ᶜ ≤
              ENNReal.ofReal (A*Real.exp (-(c*L*t^2)))) →
      (∀ i : Fin n,
        let u := physicalStagePrefix q (Fin.natAdd ℓ i)
        let j := u (Fin.last (Fin.natAdd ℓ i).val)
        let ρ := j.radius
        let ν := physicalScreeningProductLaw P L u
        let U₀ := physicalScreeningPrefixSection m hm U u
        let U₁ := physicalScreeningOnProduct m hm U u
        j.width = B*ρ ∧ j.width ≤ 8 ∧ 0 < j.delta ∧
        R/2 ≤ ρ ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 ∧ α*ρ^2 ≤ θ ∧
        (∀ x, physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
          {ω | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) ω x <
            5*j.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) ∧
        (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₀.operator ω)) ∧
        (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₁.operator ω))) →
      ∀ (x y : UnitTorus),
      let V (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
        R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀ (U' i).operator v p) (x,y)).re
      |(∫ p, V (Fin.last n) (b (Fin.last n)) p ∂μ)-(∫ p, V 0 (a 0) p ∂μ)| ≤
        ((n:ℝ)+1)*C*(z₀^2+L⁻¹) := by
  obtain ⟨C,E,hC,hE,hFlow⟩ := exists_integral_abs_physicalNormalizedPointFlow_interval_pow_le
    hm hδ hα hα' hc hA hz₁
  obtain ⟨D,hD,hJump⟩ := exists_integral_abs_physicalOrdinaryStageJumpPoint_le hm hδ hα hB hd
  let G := 2*C+4*C*E^2+D
  refine ⟨G,by dsimp only [G]; positivity,?_⟩
  intro Ω _ P _ ℓ n U q L r₀ R θ z₀ hL hz0 hz1 hr₀ hθ hR
    a b ha hb hLen hCut μ U' hPost hG hShape hTail hStage x y V
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let X (i : Fin (n+1)) (u v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
    ∫ t in u..v, physicalNormalizedPointFlow hm hr₀ hθ (U' i) R x y p t
  let Y (i : Fin n) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
    V i.succ (a i.succ) p - V i.castSucc (a i.succ) p
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hFirst (i : Fin (n+1)) : (∫ p, |X i (a i) (b i) p| ∂μ) ≤ C*(2*z₀^2+4*E^2/L) := by
    have h := hFlow μ hL₀ hz0 hz1 hr₀ hθ hR (hLen i).1 (hLen i).2 (U' i) (hShape i)
      (fun v hv ↦ (hG i).mono (fun p hp ↦ hp v ⟨hv.1.le,hv.2⟩)) (hTail i) x y 1 Nat.one_pos
    simpa only [X,Nat.cast_one,mul_one,pow_one] using h.2
  have hSecond (i : Fin n) : (∫ p, |Y i p| ∂μ) ≤ D/L := by
    obtain ⟨hWidth,hSmall,hΔ,hρR,hρHalf,hπ,hTime,hOut,hRare,hGap₀,hGap₁⟩ := hStage i
    have h := hJump P U q (Fin.natAdd ℓ i) hL hR hr₀ (hCut i) hWidth hSmall hΔ
      hρR hρHalf hπ hTime hOut hRare hGap₀ hGap₁ x y
    simpa only [Y,V,U',ordinaryEffectivePath,physicalScreeningSuffixSection,physicalScreeningOnSchedulePrefix_operator,
      Nat.add_succ] using h
  have h := abs_integral_physicalNormalizedPoint_suffix_sub_le hm hr₀ hθ hδ U q (μ := μ) a ha (hLen (Fin.last n)).1
    R x y (C*(2*z₀^2+4*E^2/L)) (D/L) (by positivity) hPost
    (fun i ↦ by simpa only [hb i] using hG i.castSucc) (hG (Fin.last n))
    (fun i ↦ by simpa only [hb i] using hFirst i.castSucc) hSecond (hFirst (Fin.last n))
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ (n:ℝ)+1 by positivity))
  dsimp only [G]
  simp only [div_eq_mul_inv]
  nlinarith only [mul_nonneg hD (sq_nonneg z₀),mul_nonneg (by positivity : 0 ≤ 2*C) (inv_nonneg.mpr hL₀.le),
    mul_nonneg (by positivity : 0 ≤ 4*C*E^2) (sq_nonneg z₀)]

end FixedMass
