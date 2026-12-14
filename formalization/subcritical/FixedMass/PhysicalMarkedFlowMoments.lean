import FixedMass.PhysicalMarkedFlowEnvelope
import FixedMass.PhysicalKernelSourceCellMoments
import FixedMass.RoughIntegralMoments

/-! The continuous marked flow uses one actual rough field moment and
the fourth-order spatial normalization of a tested marked cell. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integral_abs_pow_le_two_local_envelopes {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F X Y : Ω → ℝ} (hF : Measurable F) {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b)
    {n : ℕ} (hn : 0 < n) (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω)
    (hXI : Integrable (fun ω => (X ω)^n) P) (hYI : Integrable (fun ω => (Y ω)^n) P)
    (hXM : (∫ ω, (X ω)^n ∂P) ≤ b^n) (hYM : (∫ ω, (Y ω)^n ∂P) ≤ b^n)
    (hEnvelope : ∀ᵐ ω ∂P, |F ω| ≤ D*(X ω+Y ω)) :
    Integrable (fun ω => |F ω|^n) P ∧ (∫ ω, |F ω|^n ∂P) ≤ ((4*D)*b)^n := by
  have hPoint : ∀ᵐ ω ∂P, |F ω|^n ≤ (2*D)^n*((X ω)^n+(Y ω)^n) := by
    filter_upwards [hEnvelope] with ω hω
    have hXY : X ω+Y ω ≤ 2*max (X ω) (Y ω) := by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc
      _ ≤ (D*(X ω+Y ω))^n := pow_le_pow_left₀ (abs_nonneg _) hω n
      _ ≤ (D*(2*max (X ω) (Y ω)))^n :=
        pow_le_pow_left₀ (mul_nonneg hD (add_nonneg (hX ω) (hY ω))) (mul_le_mul_of_nonneg_left hXY hD) n
      _ = (2*D)^n*(max (X ω) (Y ω))^n := by rw [← mul_assoc,mul_comm D 2,mul_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total (X ω) (Y ω) with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (hX ω) _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (hY ω) _)
  have hDom := (hXI.add hYI).const_mul ((2*D)^n)
  have hFI : Integrable (fun ω => |F ω|^n) P := hDom.mono' (hF.abs.pow_const n).aestronglyMeasurable
    (hPoint.mono fun ω hω => by rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)])
  refine ⟨hFI,?_⟩
  have hTwo : (2:ℝ) ≤ 2^n := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
  calc
    _ ≤ ∫ ω,(2*D)^n*((X ω)^n+(Y ω)^n) ∂P := integral_mono_ae hFI hDom hPoint
    _ ≤ (2*D)^n*(b^n+b^n) := by
      rw [integral_const_mul,integral_add hXI hYI]
      exact mul_le_mul_of_nonneg_left (add_le_add hXM hYM) (by positivity)
    _ ≤ (2*D)^n*(2^n*b^n) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwo (pow_nonneg hb _)) (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow]; congr 1; ring

set_option maxHeartbeats 2600000 in
theorem exists_integral_physicalMarkedFlowEnvelope_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {L r z₀ : ℝ} [Fact (0 < (1 : ℝ)/r)],
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hr : 0 < r), r ≤ 1/2 → 2*Real.pi*r ≤ 1 →
      4*(α*r^2) ≤ 1 → ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let V := fun ω ↦ effectivePotential K (U.operator ω)
      let J := fun ω ↦ effectiveMarked K (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → P (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x y : UnitTorus) (n : ℕ),
        Integrable (fun ω ↦ |physicalMarkedFlowEnvelope ht m r α (V ω) (J ω) x y|^n) P ∧
        (∫ ω, |physicalMarkedFlowEnvelope ht m r α (V ω) (J ω) x y|^n ∂P) ≤
          (B*(z₀+C*Real.sqrt (n : ℝ)/Real.sqrt L))^n := by
  obtain ⟨B,hB,hFlow⟩ := exists_abs_physicalMarkedFlowEnvelope_le_rough hm hδ hα hα'
  obtain ⟨C,hC,hMom⟩ := exists_screenedRoughKernelSupremum_all_moments hm hδ hα hc hA hz₁
  obtain ⟨D,hD,hCap⟩ := exists_physicalRoughKernelEnvelope_le_of_gap hm hδ hα
  refine ⟨4*B,C,by positivity,hC,?_⟩
  intro Ω _ P _ L r z₀ _ hL hz₀ hzUpper hr hHalf hπ hTime U hGap ht K V J hTail x y n
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero,integrable_const,integral_const,measureReal_univ_eq_one,one_smul,le_refl,and_self]
  have hn₀ : 0 < n := Nat.pos_of_ne_zero hn
  have hr₁ : r ≤ 1 := hHalf.trans (by norm_num)
  let R (u : UnitTorus) (ω : Ω) := physicalRoughKernelSupremum ht r (V ω) u
  let F (ω : Ω) := physicalMarkedFlowEnvelope ht m r α (V ω) (J ω) x y
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hJ (f : UnitTorusL2) : Measurable (fun ω ↦ J ω f) :=
    measurable_effectiveMarked_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hRm (u : UnitTorus) : Measurable (R u) := measurable_physicalRoughKernelSupremum ht hr V hV u
  have hPair : Measurable (fun ω : Ω => ((x,y),ω)) := measurable_const.prodMk measurable_id
  have hFm : Measurable F := by
    have h := (measurable_physicalMarkedFlowEnvelope_joint ht m r α V J hV hJ).comp hPair
    simpa only [F,Function.comp_def] using h
  have hR₀ (u : UnitTorus) (ω : Ω) : 0 ≤ R u ω := physicalRoughKernelSupremum_nonneg ht hr (V ω) u
  have hRb : ∀ᵐ ω ∂P, ∀ u, R u ω ≤ D := hGap.mono fun ω hω u ↦
    (physicalRoughKernelSupremum_le_iff ht hr (V ω) u).2 fun a _ b ↦ hCap hr hr₁ hπ hTime U ω hω a b
  have hEnvelope : ∀ᵐ ω ∂P, |F ω| ≤ B*(R x ω+R y ω) := hGap.mono fun ω hω =>
    hFlow hr hHalf hπ hTime U ω hω x y
  let b := z₀+C*Real.sqrt (n : ℝ)/Real.sqrt L
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hLp (u : UnitTorus) : eLpNorm (R u) n P ≤ ENNReal.ofReal b :=
    hMom P hL hz₀ hzUpper hr hr₁ hπ hTime U hGap hTail u n hn₀
  have hRI (u : UnitTorus) : Integrable (fun ω => (R u ω)^n) P := by
    refine (integrable_const (D^n)).mono' ((hRm u).pow_const n).aestronglyMeasurable ?_
    filter_upwards [hRb] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg (hR₀ u ω) _)]
    exact pow_le_pow_left₀ (hR₀ u ω) (hω u) n
  have hRM (u : UnitTorus) : (∫ ω,(R u ω)^n ∂P) ≤ b^n :=
    (eLpNorm_nonneg_nat_le_iff P (hR₀ u) hb hn₀ (hRI u)).1 (hLp u)
  exact integral_abs_pow_le_two_local_envelopes hFm hB hb hn₀ (hR₀ x) (hR₀ y)
    (hRI x) (hRI y) (hRM x) (hRM y) hEnvelope

set_option maxHeartbeats 2600000 in
theorem exists_integral_screened_physicalMarkedFlowCellPairing_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {L ρ r z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)],
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hρ : 0 < ρ), 0 < r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hρ δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let V := fun ω ↦ effectivePotential K (U.operator ω)
      let J := fun ω ↦ effectiveMarked K (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → P (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus),
      MeasurableSet S → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ {b w : ℝ}, 0 ≤ b → 0 < w → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (b/r^4)*w) →
      ∀ n : ℕ, let F (p : (UnitTorus × UnitTorus) × Ω) :=
          physicalMarkedFlowKernel ht m ρ α (V p.2) (J p.2) p.1.1 p.1.2
        let Z (ω : Ω) := physicalKernelSourceCellPairing F ψ S ω/((ρ/r)^4*w)
        Integrable (fun ω ↦ |Z ω|^n) P ∧
          (∫ ω, |Z ω|^n ∂P) ≤ (B*b*(z₀+C*Real.sqrt (n : ℝ)/Real.sqrt L))^n := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_physicalMarkedFlowEnvelope_pow_le hm hδ hα hα' hc hA hz₁
  obtain ⟨B₀,hB₀,hCell⟩ := exists_integral_physicalKernelSourceCellPairing_normalized_pow_le
  refine ⟨B₀*B,C,by positivity,hC,?_⟩
  intro Ω _ P _ L ρ r z₀ _ hL hz₀ hzUpper hρ hr hHalf hπ hTime U hGap ht K V J hTail ψ S hS hSVolume b w hb hw hψ n F Z
  by_cases hn : n = 0
  · simp [hn]
  let b' := b/ρ^2
  let w' := (ρ/r)^2*w
  let M := B*(z₀+C*Real.sqrt (n : ℝ)/Real.sqrt L)
  have hb' : 0 ≤ b' := by dsimp only [b']; positivity
  have hw' : 0 < w' := by dsimp only [w']; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hψ' (x : UnitTorus) (hx : x ∈ S) (y : UnitTorus) : ‖ψ (x,y)‖ ≤ (b'/r^2)*w' := by
    refine (hψ x hx y).trans_eq ?_
    dsimp only [b',w']
    field_simp [hρ.ne',hr.ne']
    ring
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (ρ^2) hm (pow_pos hρ 2) f
  have hJ (f : UnitTorusL2) : Measurable (fun ω ↦ J ω f) :=
    measurable_effectiveMarked_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (ρ^2) hm (pow_pos hρ 2) f
  have hF : Measurable F := measurable_physicalMarkedFlowKernel ht m ρ α V J hV hJ
  have hScaled (x y : UnitTorus) (ω : Ω) :
      |physicalKernelScaleEnvelope ρ F ((x,y),ω)|^n =
        (ρ^2)^n*|physicalMarkedFlowEnvelope ht m ρ α (V ω) (J ω) x y|^n := by
    have h : physicalKernelScaleEnvelope ρ F ((x,y),ω) =
        ρ^2*physicalMarkedFlowEnvelope ht m ρ α (V ω) (J ω) x y := by
      dsimp only [physicalKernelScaleEnvelope,physicalMarkedFlowEnvelope,F]
      ring
    calc
      _ = |ρ^2*physicalMarkedFlowEnvelope ht m ρ α (V ω) (J ω) x y|^n :=
        congrArg (fun x : ℝ => |x|^n) h
      _ = _ := by
        rw [abs_mul,mul_pow]
        exact congrArg (fun t : ℝ => t^n*|physicalMarkedFlowEnvelope ht m ρ α (V ω) (J ω) x y|^n)
          (abs_of_nonneg (sq_nonneg ρ))
  have hFm (x y : UnitTorus) : Integrable (fun ω ↦ |physicalKernelScaleEnvelope ρ F ((x,y),ω)|^n) P ∧
      (∫ ω, |physicalKernelScaleEnvelope ρ F ((x,y),ω)|^n ∂P) ≤ (ρ^2*M)^n := by
    obtain ⟨hI,hLe⟩ := hMom P hL hz₀ hzUpper hρ hHalf hπ hTime U hGap hTail x y n
    simp_rw [hScaled]
    refine ⟨hI.const_mul _,?_⟩
    rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left hLe (pow_nonneg (sq_nonneg ρ) _)
  obtain ⟨hI,hLe⟩ := hCell P hρ hr hb' hw' F hF ψ S hS hSVolume hψ'
    (mul_nonneg (sq_nonneg ρ) hM) (Nat.pos_of_ne_zero hn) hFm
  have hNorm : (ρ/r)^2*w' = (ρ/r)^4*w := by dsimp only [w']; ring
  rw [hNorm] at hI hLe
  refine ⟨hI,hLe.trans_eq ?_⟩
  dsimp only [b',M]
  congr 1
  field_simp [hρ.ne']
  ring

end FixedMass
