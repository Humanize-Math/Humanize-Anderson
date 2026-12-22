import PAM4D.WilsonSectorActualLowPrefix
import PAM4D.WilsonSectorClosedCoupling
import PAM4D.WilsonBareCap
import PAM4D.WilsonSectorActualHighBootstrap
import PAM4D.LowTrajectoryBootstrap
import PAM4D.TorusBareEnvelope

/-! Closing the mixed-sector low Wilson trajectory from its ultraviolet entry. -/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal Interval

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 2600000 in
theorem wilsonSectorActualLowBootstrap {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c a₀ ν D E B₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2)
    (hν : 2 < ν) (hD : 0 ≤ D) (hE : 0 ≤ E) (hB₀ : 0 ≤ B₀) :
    ∃ A₁ A₂ Aq K η : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ 0 < Aq ∧ 0 < K ∧ 0 < η ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huSector : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      (N : ℕ) (hN : 2 ≤ N) (g : ℝ) {ε h : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) (hh : 0 < h),
      let T := wilsonSectorFullEnd ε ρ γ a₀
      let M := 2*N+1
      let huRe (i : V) := hc.trans_le (huSector i)
      let hm₀ (i : V) := ha₀.trans_le (hm i)
      let K₀ (i : V) := angledConvolutionResolvent4 L (hu i) (huRe i) (m i) (hm₀ i)
      let Q (v : ℝ) (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K₀ i) (v*g)
      let G (v : ℝ) : V → ℂ[X] := fun _ ↦ monomial 1 ((v*g : ℝ) : ℂ)
      let q (v : ℝ) := wilsonBareCap A hAM hMom M K₀ (v*g) ε
      let Y (v : ℝ) := wilsonSectorLogArityCap (P := P) p u m hu huRe hm₀ hε hδ ρ γ a₀ (G v) (Q v) M A
      let Yp (v : ℝ) {k : ℕ} (hk : 0 < k) := wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm₀ (G v) (Q v) M hε hδ ρ γ a₀ A hk
      let a (v t : ℝ) := (wilsonSectorLogLocalMeanCap (P := P) u m hu huRe hm₀ (G v) (Q v) M hε hδ ρ γ a₀ A t).toReal
      h ≤ η → T*h ≤ η → K * (N + 2 : ℝ) * h ≤ η →
      (∀ v ∈ Icc 0 1, q v ≤ Aq*h →
        (∀ k ∈ Finset.Icc 3 (N+1), (Y v k 0).toReal ≤ E * B₀ ^ k * (k.factorial : ℝ) * h^(k-1)) ∧
        ((Y v 2 0).toReal ≤ D*h ∧ (Yp v (k := 2) (by decide) 0).toReal ≤ D*h ∧
          (Yp v (k := 1) (by decide) 0).toReal ≤ D*h) ∧ q v ≤ D*h + a v 0) →
      ∀ v ∈ Icc 0 1, q v < Aq*h ∧ ∀ t ∈ Ico 0 T,
        (Y v 1 t).toReal < A₁*h ∧ (Y v 2 t).toReal < A₂*h := by
  obtain ⟨C,hC,hPrefix⟩ := wilsonSectorActualLowPrefix (P := P) hp hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  have hW (k : ℕ) : 0 < wilsonWeight ν k := by unfold wilsonWeight; positivity
  let A (a : ℝ) := max 1 a / wilsonWeight ν 2
  have hAP (a : ℝ) : 0 < A a := div_pos (zero_lt_one.trans_le (le_max_left _ _)) (hW 2)
  have hHigh (a : ℝ) := wilsonSectorActualHighBootstrap (P := P) hp hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall hν (hAP a) hE hB₀
  let K (a : ℝ) := (hHigh a).choose
  let η₀ (a : ℝ) := (hHigh a).choose_spec.choose
  have hK (a : ℝ) : 0 < K a := (hHigh a).choose_spec.choose_spec.1
  have hη₀ (a : ℝ) : 0 < η₀ a := (hHigh a).choose_spec.choose_spec.2.1
  let D₃ (a : ℝ) := A a * K a * wilsonWeight ν 3
  have hD₃ (a : ℝ) : 0 ≤ D₃ a := mul_nonneg (mul_nonneg (hAP a).le (hK a).le) (hW 3).le
  let S (a b : ℝ) := 2 * D₃ b + 4 * (|a| * |b|)
  have hS (a b : ℝ) : 0 ≤ S a b :=
    add_nonneg (mul_nonneg (by norm_num) (hD₃ b)) (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  obtain ⟨A₁,A₂,Aq,θ,hA₁,hA₂,hAq,hθ,hLow⟩ := lowCumulant_trajectory_bootstrap_of_prefix hC hD S hS
  let η := min θ (min (η₀ A₂) (η₀ A₂ / A₁))
  have hη : 0 < η := lt_min hθ (lt_min (hη₀ A₂) (div_pos (hη₀ A₂) hA₁))
  refine ⟨A₁,A₂,Aq,K A₂,η,hA₁,hA₂,hAq,hK A₂,hη,?_⟩
  intro V _ _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion Aω hAω hAM hMom u m hu huSector hm N hN g ε h hε hερ hh
    T M huRe hm₀ K₀ Q G q Y Yp a hhη hTh hNh hEntry
  have hT : 0 < T := by
    dsimp only [T]
    rw [wilsonSectorFullEnd_eq ha₀]
    exact add_pos_of_nonneg_of_pos (Real.log_nonneg ((one_le_div hε).2 hερ)) (by positivity)
  have hG₁ (i : V) : VanishesBelow 1 (G 1 i) := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hQ₁ (i : V) : VanishesBelow 2 (Q 1 i) := by
    simpa only [Q, K₀, one_mul] using stochasticNormalizedBarePolynomial_vanishesBelow_two W hφM hB ξ hξ hVersion
      Aω hAω hAM hMom (hu i) (huRe i) (hm₀ i) M g
  have hQres (v : ℝ) (i : V) : rescaleCoupling v (Q 1 i) = Q v i := by
    symm
    simpa only [Q, one_mul] using stochasticNormalizedBarePolynomial_rescale Aω hAM hMom M (K₀ i) g v
  have hGres (v : ℝ) (i : V) : rescaleCoupling v (G 1 i) = G v i := by
    simp only [G, rescaleCoupling_monomial, pow_one, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
  have hQ (v : ℝ) (i : V) : VanishesBelow 2 (Q v i) := by
    intro j hj
    rw [← hQres, rescaleCoupling_coeff, hQ₁ i j hj, smul_zero]
  have hG (v : ℝ) (i : V) : VanishesBelow 1 (G v i) := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hExt (k : ℕ) (hk : 0 < k) : ∃ X : ℝ → ℝ → ℝ,
      ContinuousOn (uncurry X) ((univ : Set ℝ) ×ˢ Icc 0 T) ∧
      ∀ v t, t ∈ Ico 0 T → X v t = (Y v k t).toReal := by
    obtain ⟨X,hX,hXE⟩ := wilsonSectorLogArityCap_rescaleCoupling_continuous_extension p M k ⟨0,hk⟩ hL W hφ hcφ
      hφM hB ξ hξ hVersion Aω hAω hAM hMom u m hu huRe hm₀ hG₁ hQ₁ hε hρ hγ ha₀ hδ hερ
    exact ⟨X,hX,fun v t ht ↦ by simpa only [hGres, hQres] using hXE v t ht⟩
  obtain ⟨x₁,hx₁,hE₁⟩ := hExt 1 (by decide)
  obtain ⟨x₂,hx₂,hE₂⟩ := hExt 2 (by decide)
  have hZero (k : ℕ) (X : ℝ → ℝ → ℝ) (hX : ContinuousOn (uncurry X) (univ ×ˢ Icc 0 T))
      (hXE : ∀ v t, t ∈ Ico 0 T → X v t = (Y v k t).toReal) (t : ℝ) (ht : t ∈ Icc 0 T) : X 0 t = 0 := by
    have hZ : EqOn (X 0) (fun _ ↦ 0) (Ico 0 T) := by
      intro s hs
      rw [hXE 0 s hs]
      simpa only [hGres, hQres, ENNReal.toReal_zero] using congrArg ENNReal.toReal
        (wilsonSectorLogArityCap_rescaleCoupling_zero (P := P) p M k u m hu huRe hm₀ hG₁ hQ₁ (ρ := ρ) (γ := γ)
          (a₀ := a₀) hε hδ Aω s)
    have hXC : ContinuousOn (X 0) (Icc 0 T) := hX.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨mem_univ _,hs⟩)
    have hCl : closure (Ico 0 T) = Icc 0 T := closure_Ico hT.ne
    exact hZ.of_subset_closure hXC continuousOn_const Ico_subset_Icc_self (le_of_eq hCl.symm) ht
  have hqC := (wilsonBareCap_homotopy_continuous Aω hAM hMom M K₀ g ε).continuousOn (s := Icc 0 1)
  have hq₀ : q 0 = 0 := by simp [q]
  have hhθ : h ≤ θ := hhη.trans (min_le_left _ _)
  have hThθ : T*h ≤ θ := hTh.trans (min_le_left _ _)
  have hNη : K A₂ * (N + 2 : ℝ) * h ≤ η₀ A₂ := hNh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAη : A₁*h ≤ η₀ A₂ := by
    rw [mul_comm]
    exact (le_div_iff₀ hA₁).mp (hhη.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hAll := hLow hh hT hhθ hThθ x₁ x₂ q (hx₁.mono (prod_mono_left (subset_univ _)))
    (hx₂.mono (prod_mono_left (subset_univ _))) hqC
    (fun t ht ↦ ⟨hZero 1 x₁ hx₁ hE₁ t ht,hZero 2 x₂ hx₂ hE₂ t ht⟩) hq₀ (fun v hv hBoot hQv ↦ by
      obtain ⟨hUVHigh,hUVLow,hUVBare⟩ := hEntry v hv hQv
      intro T' hT'
      let x (k : ℕ) (t : ℝ) := (Y v k (wilsonClipClock T' t)).toReal
      let y (k : ℕ) (hk : 0 < k) (t : ℝ) := (Yp v hk (wilsonClipClock T' t)).toReal
      have hInside (t : ℝ) (ht : t ∈ Icc 0 T') : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans_lt hT'.2⟩
      have hBoot' (t : ℝ) (ht : t ∈ Ico 0 T) : (Y v 1 t).toReal ≤ A₁*h ∧ (Y v 2 t).toReal ≤ A₂*h := by
        rw [← hE₁ v t ht, ← hE₂ v t ht]
        exact hBoot t ⟨ht.1,ht.2.le⟩
      have hHi := (hHigh A₂).choose_spec.choose_spec.2.2 hL W hφ hcφ hφM hB ξ hξ hVersion Aω hAω hAM hMom
        u m hu huSector hm (hG v) (hQ v) N hN hh hA₁.le hε hερ hT'.1 hT'.2 hNη hAη hUVHigh
        (fun t ht ↦ (hBoot' t (hInside t ht)).1) (fun t ht ↦ by
          refine (hBoot' t (hInside t ht)).2.trans ?_
          dsimp only [A]
          rw [highCumulantWeight_two_normalize]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
      have hThird (t : ℝ) (ht : t ∈ Icc 0 T') : x 3 t ≤ D₃ A₂*h^2 := by
        have hK : 3 ∈ Finset.Icc 3 (N+1) := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
        have hx := (hHi t ht 3 hK).le
        change (Y v 3 t).toReal ≤ highCumulantWeight ν (A A₂) (K A₂) h 3 at hx
        dsimp only [x]
        rw [wilsonClipClock_eq ht]
        simpa only [A, D₃, highCumulantWeight_three_normalize] using hx
      have hZ : wilsonClipClock T' 0 = 0 := wilsonClipClock_eq ⟨le_rfl,hT'.1⟩
      have hUV : x 2 0 ≤ D*h ∧ y 2 (by decide) 0 ≤ D*h ∧ y 1 (by decide) 0 ≤ D*h := by
        simpa only [x,y,hZ] using hUVLow
      obtain ⟨hyC,hCov,hCovR,hMeanR,hBack,hLoc⟩ := hPrefix hL W hφ hcφ hφM hB ξ hξ hVersion Aω hAω hAM hMom
        u m hu huSector hm M (v*g) hε hερ hT'.1 hT'.2 hh hD hA₁.le hA₂.le (hD₃ A₂) (hQ v) hBoot' hThird hUV
      refine ⟨y 1 (by decide), y 2 (by decide), a v, hyC, ?_, ?_, hMeanR,hBack,?_,hUVBare⟩
      · intro t ht
        have h := hCov t ht
        change x 2 t ≤ _ at h
        simpa only [x, wilsonClipClock_eq ht, ← hE₂ v t (hInside t ht), S, abs_of_nonneg hA₁.le,
          abs_of_nonneg hA₂.le] using h
      · simpa only [S, abs_of_nonneg hA₁.le, abs_of_nonneg hA₂.le] using hCovR
      · intro t ht
        have h := hLoc t ht
        change x 1 t ≤ _ at h
        dsimp only [y]
        rw [wilsonClipClock_eq ht]
        simpa only [x, wilsonClipClock_eq ht, ← hE₁ v t (hInside t ht)] using h)
  intro v hv
  refine ⟨(hAll v hv).1,fun t ht ↦ ?_⟩
  rw [← hE₁ v t ht, ← hE₂ v t ht]
  exact (hAll v hv).2 t ⟨ht.1,ht.2.le⟩

end PAM4D
