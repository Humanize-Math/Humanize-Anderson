import FixedMass.PhysicalMarkedFlowLocality
import FixedMass.PhysicalKernelSourceCellMoments

/-! The two spatial integrations keep the fourth-order amplitude of the
actual marked source-cell contribution. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedFlowCellPairing {Ω : Type*} [MeasurableSpace Ω] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) : Ω → ℝ :=
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  physicalKernelSourceCellPairing (fun p => physicalMarkedFlowKernel ht m ρ α
    (effectivePotential K (U.operator p.2)) (effectiveMarked K (U.operator p.2)) p.1.1 p.1.2) ψ S

theorem measurable_physicalMarkedFlowCellPairing {Ω : Type*} [MeasurableSpace Ω] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) :
    Measurable (physicalMarkedFlowCellPairing hm hρ hα U ψ S) :=
  measurable_physicalKernelSourceCellPairing _ (measurable_physicalMarkedFlowKernel
    (mul_pos hα (sq_pos_of_pos hρ)) m ρ α _ _
    (fun f => (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst)
    (fun f => (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).snd.fst)) ψ S

theorem continuous_physicalMarkedFlowKernel_of_gap {Ω : Type*} [MeasurableSpace Ω]
    {m δ ρ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hρ : 0 < ρ) (hα : 0 < α) (hα' : 2*α < 1)
    (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hGap : physicalScreeningGapAt m hm hρ δ (U.operator ω)) :
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    Continuous (uncurry (physicalMarkedFlowKernel ht m ρ α (effectivePotential K (U.operator ω))
      (effectiveMarked K (U.operator ω)))) := by
  intro ht K
  let V := effectivePotential K (U.operator ω)
  let J := effectiveMarked K (U.operator ω)
  have hαHalf : α < 1/2 := by linarith only [hα']
  have hTime : cutoffTime ρ 0 = ρ^2 := by simp [cutoffTime]
  have hV := physicalHeatSmoothedKernel_effectivePotential_real hm hδ hρ ht U ω hGap
  have hJ := physicalHeatSmoothedKernel_effectiveMarked_real hm hδ hρ ht U ω hGap
  have hEq : uncurry (physicalMarkedFlowKernel ht m ρ α V J) = fun p =>
      (physicalHeatSmoothedKernel ht (J*cutoffHeatLog m hρ 0*V) p).re+
        (physicalHeatSmoothedKernel ht (V*cutoffHeatLog m hρ 0*J) p).re := by
    funext p
    change physicalMixedMarkedFlowTerm ht m ρ α J V p.1 p.2+
      physicalMixedMarkedFlowTerm ht m ρ α V J p.1 p.2 = _
    rw [physicalMixedMarkedFlowTerm_eq_operator hρ hρ hα hαHalf 0 hTime J V hJ hV,
      physicalMixedMarkedFlowTerm_eq_operator hρ hρ hα hαHalf 0 hTime V J hV hJ]
  rw [hEq]
  exact (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht _)).add
    (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht _))

set_option maxHeartbeats 1300000 in
theorem exists_abs_physicalWeighted_sourceCell_le {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ρ D w : ℝ}, 0 < ρ → 0 ≤ D → 0 ≤ w →
      ∀ (S : Set UnitTorus), MeasurableSet S → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (F : C(UnitTorus × UnitTorus, ℝ)),
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      (∀ x ∈ S, ∀ y, ρ^4*|F (x,y)| ≤ D*Real.exp (-γ*(dist x y/ρ))) →
      |∫ p in S ×ˢ univ, ψ p*F p ∂(volume : Measure UnitTorus).prod volume| ≤ w*D*B*ρ^4 := by
  obtain ⟨B,hB,hExp⟩ := exists_unitTorus_integral_exp_distance_le_all_scales hγ
  refine ⟨B,hB,?_⟩
  intro ρ D w hρ hD hw S hS hSVolume ψ F hψ hF
  let μ : Measure UnitTorus := volume
  let ν : Measure (UnitTorus × UnitTorus) := μ.prod μ
  let G (p : UnitTorus × UnitTorus) := (w*D/ρ^4)*Real.exp (-γ*(dist p.1 p.2/ρ))
  have hC : Continuous G := by unfold G; fun_prop
  have hGI : Integrable G ((μ.restrict S).prod μ) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFI : Integrable (fun p => ψ p*F p) ((μ.restrict S).prod μ) :=
    (ψ.continuous.mul F.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPt : ∀ᵐ p ∂(μ.restrict S).prod μ, ‖ψ p*F p‖ ≤ G p := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ.restrict S) (ν := μ)).ae (ae_restrict_mem hS)] with p hp
    rw [norm_mul,Real.norm_eq_abs]
    have h : |F p| ≤ (D*Real.exp (-γ*(dist p.1 p.2/ρ)))/ρ^4 := (le_div_iff₀ (pow_pos hρ 4)).2 (by
      rw [mul_comm]
      exact hF p.1 hp p.2)
    exact (mul_le_mul (hψ p.1 hp p.2) h (abs_nonneg _) hw).trans_eq (by dsimp only [G]; ring)
  have hEq : ν.restrict (S ×ˢ univ) = (μ.restrict S).prod μ := by
    change (μ.prod μ).restrict (S ×ˢ univ) = (μ.restrict S).prod μ
    rw [← Measure.prod_restrict S univ,Measure.restrict_univ]
  rw [hEq]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hFI.norm hGI hPt).trans ?_)
  rw [integral_prod _ hGI]
  have hI (x : UnitTorus) : (∫ y : UnitTorus,G (x,y) ∂μ) ≤ w*D*B := by
    rw [show (fun y : UnitTorus => G (x,y)) = fun y => (w*D/ρ^4)*Real.exp (-γ*(dist x y/ρ)) from rfl,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hExp hρ x) (by positivity)).trans_eq (by field_simp [hρ.ne']; ring)
  refine (integral_mono hGI.integral_prod_left (integrable_const _) hI).trans ?_
  rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
  exact (mul_le_mul_of_nonneg_right hSVolume (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedFlowCellPairing_locality {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {ρ R : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ), ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) → ∀ (z : UnitTorus) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (ρ/2) → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ (U U' : ScreeningPotentialSection Ω) (ω ω' : Ω),
      physicalScreeningGapAt m hm hρ δ (U.operator ω) →
      physicalScreeningGapAt m hm hρ δ (U'.operator ω') →
      (∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall z R → U'.value (ω',w) = U.value (ω,w)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {w : ℝ}, 0 ≤ w →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      |physicalMarkedFlowCellPairing hm hρ hα U ψ S ω - physicalMarkedFlowCellPairing hm hρ hα U' ψ S ω'| ≤
        w*B*ρ^4*Real.exp (-γ*(R/ρ)) := by
  obtain ⟨A,γ,hA,hγ,hPoint⟩ := exists_physicalMarkedFlowKernel_decay_and_locality hm hδ hα hα'
  obtain ⟨B,hB,hCell⟩ := exists_abs_physicalWeighted_sourceCell_le hγ
  refine ⟨A*B,γ,mul_nonneg hA hB,hγ,?_⟩
  intro Ω _ ρ R _ hρ hHalf hπ hTime hRadius z S hS hSub hVol U U' ω ω' hGap hGap' hAgree ψ w hw hψ
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let F (U : ScreeningPotentialSection Ω) (ω : Ω)
      (hG : physicalScreeningGapAt m hm hρ δ (U.operator ω)) : C(UnitTorus × UnitTorus, ℝ) :=
    ⟨uncurry (physicalMarkedFlowKernel ht m ρ α (effectivePotential K (U.operator ω))
      (effectiveMarked K (U.operator ω))),continuous_physicalMarkedFlowKernel_of_gap hm hδ hρ hα hα' U ω hG⟩
  let G := F U ω hGap
  let G' := F U' ω' hGap'
  let E := A*Real.exp (-γ*(R/ρ))
  let μ : Measure (UnitTorus × UnitTorus) := ((volume : Measure UnitTorus).prod volume).restrict (S ×ˢ univ)
  have hI : Integrable (fun p => ψ p*G p) μ :=
    (ψ.continuous.mul G.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI' : Integrable (fun p => ψ p*G' p) μ :=
    (ψ.continuous.mul G'.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound (x : UnitTorus) (hx : x ∈ S) (y : UnitTorus) :
      ρ^4*|(G-G') (x,y)| ≤ E*Real.exp (-γ*(dist x y/ρ)) :=
    (hPoint hρ hHalf hπ hTime hRadius z U U' ω ω' hGap hGap' hAgree x y).2 (Metric.mem_closedBall.1 (hSub hx))
  change |(∫ p,ψ p*G p ∂μ)-(∫ p,ψ p*G' p ∂μ)| ≤ _
  rw [← integral_sub hI hI']
  have hEq : (fun p => ψ p*G p-ψ p*G' p) = fun p => ψ p*(G-G') p := by
    funext p
    rw [ContinuousMap.sub_apply,mul_sub]
  rw [hEq]
  exact (hCell hρ (by dsimp only [E]; positivity) hw S hS hVol ψ (G-G') hψ hBound).trans_eq (by
    dsimp only [E]
    ring)

end FixedMass
