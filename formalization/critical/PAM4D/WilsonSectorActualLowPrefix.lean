import PAM4D.WilsonSectorActualCovarianceVolterra
import PAM4D.WilsonSectorActualProjectedCovariance
import PAM4D.WilsonSectorActualProjectedMean
import PAM4D.WilsonSectorActualLocalMean
import PAM4D.LowTrajectorySourceBounds

/-! The three low-channel inequalities on a compact mixed-sector Wilson prefix. -/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1600000 in
theorem wilsonSectorActualLowPrefix {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c a₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huSector : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      (M : ℕ) (g : ℝ) {ε T : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) (hT₀ : 0 ≤ T) (hT : T < wilsonSectorFullEnd ε ρ γ a₀)
      {h D A₁ A₂ D₃ : ℝ} (hh : 0 < h) (hD : 0 ≤ D) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hD₃ : 0 ≤ D₃),
      let S := 2 * D₃ + 4 * (A₁ * A₂)
      let huRe (i : V) := hc.trans_le (huSector i)
      let hm₀ (i : V) := ha₀.trans_le (hm i)
      let K (i : V) := angledConvolutionResolvent4 L (hu i) (huRe i) (m i) (hm₀ i)
      let Q (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K i) g
      let G : V → ℂ[X] := fun _ ↦ monomial 1 (g : ℂ)
      let Y := wilsonSectorLogArityCap (P := P) p u m hu huRe hm₀ hε hδ ρ γ a₀ G Q M A
      let Yp {k : ℕ} (hk : 0 < k) := wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm₀ G Q M hε hδ ρ γ a₀ A hk
      let x (k : ℕ) (t : ℝ) := (Y k (wilsonClipClock T t)).toReal
      let y (k : ℕ) (hk : 0 < k) (t : ℝ) := (Yp hk (wilsonClipClock T t)).toReal
      let a (t : ℝ) := (wilsonSectorLogLocalMeanCap (P := P) u m hu huRe hm₀ G Q M hε hδ ρ γ a₀ A t).toReal
      (∀ i, VanishesBelow 2 (Q i)) →
      (∀ v ∈ Ico 0 (wilsonSectorFullEnd ε ρ γ a₀), (Y 1 v).toReal ≤ A₁*h ∧ (Y 2 v).toReal ≤ A₂*h) →
      (∀ t ∈ Icc 0 T, x 3 t ≤ D₃*h^2) →
      (x 2 0 ≤ D*h ∧ y 2 (by decide) 0 ≤ D*h ∧ y 1 (by decide) 0 ≤ D*h) →
        Continuous (y 2 (by decide)) ∧
        (∀ t ∈ Icc 0 T, x 2 t ≤ C * (D*h + S*h^2*t)) ∧
        (∀ t ∈ Icc 0 T, y 2 (by decide) t ≤ C * (D*h * Real.exp (-2*t) +
          S*h^2 * ∫ s in (0 : ℝ)..t, Real.exp (-2*(t-s)))) ∧
        (∀ t ∈ Icc 0 T, y 1 (by decide) t ≤ C * (D*h + ∫ s in (0 : ℝ)..t, y 2 (by decide) s + A₁^2*h^2)) ∧
        (∀ t ∈ Icc 0 T, a t ≤ C / 2 * (A₂*h + A₁^2*h^2)) ∧
        (∀ t ∈ Icc 0 T, x 1 t ≤ y 1 (by decide) t + C * a t) := by
  obtain ⟨C₀x,Cx,hC₀x,hCx,hCov⟩ := wilsonSectorActualCovarianceVolterra (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  obtain ⟨C₀y,Cy,hC₀y,hCy,hCovR⟩ := wilsonSectorActualProjectedCovarianceVolterra (P := P) hp hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  obtain ⟨C₀m,Cm,hC₀m,hCm,hMeanR⟩ := wilsonSectorActualProjectedMeanVolterra (P := P) hp hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  obtain ⟨Cb,hCb,hBack⟩ := wilsonSectorActualLabelledBackwardMean (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  obtain ⟨Cd,hCd,hDecomp⟩ := wilsonSectorActualMean_decompose (P := P) p hδ
  let C := C₀x + Cx + C₀y + Cy + C₀m + Cm + Cb + Cd
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C,hC,?_⟩
  intro V _ _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm M g ε T
    hε hερ hT₀ hT h D A₁ A₂ D₃ hh hD hA₁ hA₂ hD₃ S huRe hm₀ K Q G Y Yp x y a hQ hBoot h₃ hUV
  have hG (i : V) : VanishesBelow 1 (G i) := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hYN (k : ℕ) (hk : 0 < k) := wilsonSectorLogArityCap_real_regular p M k ⟨0,hk⟩ hL W hφ hcφ hφM hB ξ hξ
    hVersion A hA hAM hMom u m hu huRe hm₀ hG hQ hε hδ hρ hγ ha₀ hερ
  have hXC (k : ℕ) (hk : 0 < k) : Continuous (x k) :=
    (hYN k hk).1.comp_continuous (wilsonClipClock_continuous T)
      (fun v ↦ ⟨(wilsonClipClock_mem hT₀ v).1, (wilsonClipClock_mem hT₀ v).2.trans hT.le⟩)
  have hYPN (k : ℕ) (hk : 0 < k) := wilsonSectorLogProjectedCap_real_regular p M hk A hAM hMom u m hu huRe hm₀
    G Q hε hρ hγ ha₀ hδ
  have hYC : Continuous (y 2 (by decide)) :=
    (hYPN 2 (by decide)).1.comp_continuous (wilsonClipClock_continuous T)
      (fun v ↦ ⟨(wilsonClipClock_mem hT₀ v).1, (wilsonClipClock_mem hT₀ v).2.trans hT.le⟩)
  let Ta := wilsonSectorFullEnd ε ρ γ a₀
  have hOpen {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ Ico 0 Ta := ⟨ht.1,ht.2.trans_lt hT⟩
  have hx (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) : x k t = (Y k t).toReal := by
    dsimp only [x]
    rw [wilsonClipClock_eq ht]
  have hy (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc 0 T) : y k hk t = (Yp hk t).toReal := by
    dsimp only [y]
    rw [wilsonClipClock_eq ht]
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ x 1 t ∧ x 1 t ≤ A₁*h :=
    ⟨ENNReal.toReal_nonneg, (hx 1 ht).trans_le (hBoot t (hOpen ht)).1⟩
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ x 2 t ∧ x 2 t ≤ A₂*h :=
    ⟨ENNReal.toReal_nonneg, (hx 2 ht).trans_le (hBoot t (hOpen ht)).2⟩
  have hBoot' (v : ℝ) (hv : v ∈ Ioo 0 Ta) : Y 1 v ≤ ENNReal.ofReal (A₁*h) ∧
      Y 2 v ≤ ENNReal.ofReal (A₂*h) := by
    have hV₁ := (hYN 1 (by decide)).2 v ⟨hv.1.le,hv.2.le⟩
    have hV₂ := (hYN 2 (by decide)).2 v ⟨hv.1.le,hv.2.le⟩
    exact ⟨(ENNReal.le_ofReal_iff_toReal_le hV₁ (mul_nonneg hA₁ hh.le)).mpr (hBoot v ⟨hv.1.le,hv.2⟩).1,
      (ENNReal.le_ofReal_iff_toReal_le hV₂ (mul_nonneg hA₂ hh.le)).mpr (hBoot v ⟨hv.1.le,hv.2⟩).2⟩
  have hUniform := lowTrajectorySourceBounds hT₀ hh hA₁ hA₂ hD₃ hD hC₀ hCx hCy hCm
    (zero_le_one.trans hC₀x) (zero_le_one.trans hC₀y) (zero_le_one.trans hC₀m)
    (show Cx ≤ C by dsimp [C]; linarith) (show Cy ≤ C by dsimp [C]; linarith) (show Cm ≤ C by dsimp [C]; linarith)
    (show C₀x ≤ C by dsimp [C]; linarith) (show C₀y ≤ C by dsimp [C]; linarith) (show C₀m ≤ C by dsimp [C]; linarith)
    (hXC 1 (by decide)) (hXC 2 (by decide)) (hXC 3 (by decide)) hYC h₁ h₂ h₃
    (fun _ _ ↦ ENNReal.toReal_nonneg) hUV
    (hCov hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm hG hQ M hε hερ hT₀ hT)
    (hCovR hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm hG hQ M hε hερ hT₀ hT)
    (hMeanR hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm hG hQ M hε hερ hT₀ hT)
  let Z := wilsonSectorLogLocalMeanCap (P := P) u m hu huRe hm₀ G Q M hε hδ ρ γ a₀ A
  have hA₀ (t : ℝ) (ht : t ∈ Icc 0 T) : Z t ≤ ENNReal.ofReal (Cb * (A₂*h + (A₁*h)^2) / 2) :=
    hBack hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm M g hε hερ
      (mul_nonneg hA₁ hh.le) (mul_nonneg hA₂ hh.le) hQ hBoot' t (hOpen ht)
  exact ⟨hYC,hUniform.1,hUniform.2.1,hUniform.2.2,fun t ht ↦ by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hA₀ t ht)).trans ?_
    rw [mul_pow]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show Cb ≤ C by dsimp [C]; linarith)
      (by positivity)) (by norm_num)).trans_eq (by ring), fun t ht ↦ by
    have hZ : Z t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hA₀ t ht)
    have hYp : Yp (k := 1) (by decide) t ≠ ⊤ := (hYPN 1 (by decide)).2 t ⟨ht.1,ht.2.trans hT.le⟩
    have hb := hDecomp hL W hφ hcφ hφM hB ξ hξ hVersion A hA u m hu huRe hm₀ hG hQ M hε (ht.2.trans_lt hT)
    change Y 1 t ≤ Yp (k := 1) (by decide) t + ENNReal.ofReal Cd * Z t at hb
    rw [← ENNReal.ofReal_toReal hZ, ← ENNReal.ofReal_toReal hYp, ← ENNReal.ofReal_mul hCd,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hCd ENNReal.toReal_nonneg)] at hb
    rw [hx 1 ht, hy 1 (by decide) ht]
    exact (ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hCd ENNReal.toReal_nonneg)) hb).trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (show Cd ≤ C by dsimp [C]; linarith) ENNReal.toReal_nonneg) _)⟩

end PAM4D
