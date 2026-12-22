import PAM4D.WilsonSectorActualLowBootstrap
import PAM4D.WilsonSectorActualUVBudgets
import PAM4D.UVPeriodizedMollifierDeriv
import PAM4D.WilsonCutoffBounds
import PAM4D.WilsonLogArityCap

/-! Uniform independently angled trajectory and bare estimates for the microscopic potential. -/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal Topology

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 2600000 in
theorem wilsonActualSectorTrajectory_growing {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c a₀ ν c₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀)
    (hδSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) (hν : 2 < ν) (hc₀ : 0 < c₀)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ Λ A₁ A₂ Aq K : ℝ, 0 < Λ ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < Aq ∧ 0 < K ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L) (hε : 0 < ε)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hM : Measurable (torusRealMollifier L (realMollifierDilation4 ε φ)))
      (hB : ∀ a, |torusRealMollifier L (realMollifierDilation4 ε φ) a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huS : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {coupling : ℝ} (hCoupling : coupling ≠ 0) (hCouplingBound : |coupling| ≤ Λ)
      (N : ℕ) (hN : 2 ≤ N) (hDegree : (2*(N:ℝ)+1) ≤ c₀*(-Real.log ε)),
      let ℓ := -Real.log ε
      let M := 2*N+1
      let g := coupling / Real.sqrt ℓ
      let h := g ^ 2
      let T := wilsonSectorFullEnd ε ρ γ a₀
      let huRe (i : V) := hc.trans_le (huS i)
      let hm₀ (i : V) := ha₀.trans_le (hm i)
      let K₀ (i : V) := angledConvolutionResolvent4 L (hu i) (huRe i) (m i) (hm₀ i)
      let Q (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K₀ i) g
      let G : V → ℂ[X] := fun _ ↦ monomial 1 (g : ℂ)
      let Y := wilsonSectorLogArityCap (P := P) p u m hu huRe hm₀ hε hδ ρ γ a₀ G Q M A
      wilsonBareCap A hAM hMom M K₀ g ε ≤ Aq * h ∧
        ∀ t ∈ Icc 0 T, Y 1 t ≤ ENNReal.ofReal (A₁*h) ∧ Y 2 t ≤ ENNReal.ofReal (A₂*h) ∧
          ∀ k ∈ Finset.Icc 3 (N+1), Y k t ≤ ENNReal.ofReal (highCumulantWeight ν (A₂ / wilsonWeight ν 2) K h k) := by
  obtain ⟨C,D,B₀,hC,hD,hB₀,hUV⟩ := wilsonSectorActualUVBudgets (P := P) p hc hφ hcφ hδ hδ₁
  obtain ⟨A₁,A₂,Aq,Kl,ηl,hA₁,hA₂,hAq,hKl,hηl,hLow⟩ := wilsonSectorActualLowBootstrap (P := P) hp
    hρ hρ₁ hγ hδ hc hc₁ ha₀ hδSmall hν hD zero_le_one hB₀
  have hW₂ : 0 < wilsonWeight ν 2 := by unfold wilsonWeight; positivity
  obtain ⟨K,ηh,hK,hηh,hHigh⟩ := wilsonSectorActualHighBootstrap (P := P) hp hρ hρ₁ hγ hδ hc hc₁ ha₀
    hδSmall hν (div_pos hA₂ hW₂) zero_le_one hB₀
  let θ := min ηl (min ηh (min (ηh / A₁) (min ((2 * C^2)⁻¹) (min ((2*C*Aq)⁻¹) ((Aq^2)⁻¹)))))
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let γ' := γ/a₀ * Real.exp ((1-a₀)*ρ^2/2)
  have hγ' : 0 < γ' := mul_pos (div_pos hγ ha₀) (Real.exp_pos _)
  have hClock (ε : ℝ) : wilsonFullEnd ε ρ γ' = wilsonSectorFullEnd ε ρ γ a₀ := by
    rw [wilsonSectorFullEnd_eq ha₀]
    unfold wilsonFullEnd γ'
    congr 1
    rw [show 2*(γ/a₀*Real.exp ((1-a₀)*ρ^2/2))*Real.exp (-ρ^2/2) =
      (2*γ/a₀)*(Real.exp ((1-a₀)*ρ^2/2)*Real.exp (-ρ^2/2)) by ring, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨Λ,hΛ,hChoice⟩ := wilsonCutoff_choose_reference_growing hρ hγ' hθ (hK.trans_le (le_max_left K Kl)) hc₀
  refine ⟨Λ,A₁,A₂,Aq,K,hΛ,hA₁,hA₂,hAq,hK,?_⟩
  filter_upwards [hChoice, wilsonCutoff_eventually hρ hγ'] with ε hChoice hCut
  dsimp only at hCut
  obtain ⟨_, hερ, hε₁, hℓ₄, _, _, _, _, _⟩ := hCut
  intro V _ _ L _ B hL hε W hM hB ξ hξ hVersion A hA hAM hMom u m hu huS hm coupling hCoupling hCouplingBound
    N hN hDegree ℓ M g h T huRe hm₀ K₀ Q G Y
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hh : 0 < h := sq_pos_of_ne_zero (div_ne_zero hCoupling (Real.sqrt_pos.mpr hℓ).ne')
  have hhEq : h = coupling^2 / ℓ := by dsimp only [h,g]; rw [div_pow, Real.sq_sqrt hℓ.le]
  have hM₂ : 2 ≤ M := by dsimp [M]; omega
  have hCoup := hChoice coupling hCouplingBound N hDegree
  dsimp only at hCoup
  rw [← hhEq,hClock] at hCoup
  obtain ⟨hhθ,hTθ,hNθ,hMθ₀⟩ := hCoup
  have hMθ : ((M : ℝ)+1)*h ≤ θ := by
    simpa only [M,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,add_assoc,
      show (1:ℝ)+1=2 by norm_num] using hMθ₀
  have hθl : θ ≤ ηl := min_le_left _ _
  have hθh : θ ≤ ηh := (min_le_right _ _).trans (min_le_left _ _)
  have hθA : θ ≤ ηh / A₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθuv : θ ≤ (2 * C^2)⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hθq : θ ≤ (2 * C * Aq)⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hθsq : θ ≤ (Aq^2)⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hUvM : C^2 * ((M : ℝ)+1)*h ≤ 1/2 := by
    have hb : ((M : ℝ)+1)*h ≤ 1/(2*C^2) := by simpa only [one_div] using hMθ.trans hθuv
    have h := (le_div_iff₀ (show 0 < 2 * C^2 by positivity)).mp hb
    nlinarith only [h]
  have hUvQ : C * (Aq*h) ≤ 1/2 := by
    have hb : h ≤ 1/(2*C*Aq) := by simpa only [one_div] using hhθ.trans hθq
    have h := (le_div_iff₀ (show 0 < 2*C*Aq by positivity)).mp hb
    nlinarith only [h]
  have hUvSq : (Aq*h)^2 ≤ h := by
    have hb : h ≤ 1/(Aq^2) := by simpa only [one_div] using hhθ.trans hθsq
    have hsmall := (le_div_iff₀ (sq_pos_of_pos hAq)).mp hb
    calc
      (Aq*h)^2 = (h * Aq^2) * h := by ring
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right hsmall hh.le
      _ = _ := one_mul _
  letI : Fact (0 < L/ε) := ⟨div_pos (Fact.out : 0 < L) hε⟩
  have hL' : 1 ≤ L/ε := (le_div_iff₀ hε).mpr (by simpa using hε₁.trans hL)
  obtain ⟨hM',B',_,hB'⟩ := uvRealPeriodizedMollifier_has_bound4 hL' hφ hcφ
  have hB'₀ (a : PAMTorus (L/ε)) : |torusRealMollifier (L/ε) φ a| ≤ B' := by
    simpa only [Real.norm_eq_abs] using hB' a
  let Qv (v : ℝ) (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K₀ i) (v*g)
  let Gv (v : ℝ) : V → ℂ[X] := fun _ ↦ monomial 1 ((v*g : ℝ) : ℂ)
  let q (v : ℝ) := wilsonBareCap A hAM hMom M K₀ (v*g) ε
  let Yv (v : ℝ) := wilsonSectorLogArityCap (P := P) p u m hu huRe hm₀ hε hδ ρ γ a₀ (Gv v) (Qv v) M A
  have hEntry (v : ℝ) (hv : v ∈ Icc 0 1) (hQv : q v ≤ Aq*h) := by
    have hvg : (v*g)^2 ≤ h := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ hv.1 hv.2 2)
    exact hUV (γ := γ) hL hε hε₁ hερ hγ ha₀ W hM hB hM' hB'₀ ξ hξ hVersion A hA hAM hMom M hM₂ u m hu huS hm₀ (v*g)
      hh.le (mul_nonneg hAq.le hh.le) hvg hUvM hUvQ hUvSq hQv
  have hProduct (J : ℝ) (hJ : J ≤ max K Kl) : J * (N + 2 : ℝ) * h ≤ θ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (by positivity)) hh.le).trans hNθ
  have hLo := hLow hL W (realMollifierDilation4_continuous ε hφ)
    (realMollifierDilation4_hasCompactSupport hε hcφ) hM hB ξ hξ hVersion A hA hAM hMom u m hu huS hm N hN g hε hερ hh (hhθ.trans hθl) (hTθ.trans hθl)
    ((hProduct Kl (le_max_right _ _)).trans hθl) (fun v hv hQv ↦ by
      obtain ⟨hHi,hUVlow,hUVq⟩ := hEntry v hv hQv
      exact ⟨fun k hk ↦ by simpa only [one_mul] using hHi k (by have := (Finset.mem_Icc.mp hk).1; omega),
        hUVlow,hUVq⟩) 1 ⟨zero_le_one,le_rfl⟩
  have hq : wilsonBareCap A hAM hMom M K₀ g ε ≤ Aq*h := by simpa only [one_mul] using hLo.1.le
  have hLo' (t : ℝ) (ht : t ∈ Ico 0 T) : (Y 1 t).toReal ≤ A₁*h ∧ (Y 2 t).toReal ≤ A₂*h := by
    simpa only [one_mul] using And.intro (hLo.2 t ht).1.le (hLo.2 t ht).2.le
  have hG (i : V) : VanishesBelow 1 (G i) := fun j hj ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hj)
  have hQ (i : V) : VanishesBelow 2 (Q i) := stochasticNormalizedBarePolynomial_vanishesBelow_two W hM hB
    ξ hξ hVersion A hA hAM hMom (hu i) (huRe i) (hm₀ i) M g
  have hAη : A₁*h ≤ ηh := by rw [mul_comm]; exact (le_div_iff₀ hA₁).mp (hhθ.trans hθA)
  have hUV' := (hEntry 1 ⟨zero_le_one,le_rfl⟩ (by simpa only [q,one_mul] using hq)).1
  have hBefore (t : ℝ) (ht : t ∈ Ico 0 T) :
      Y 1 t ≤ ENNReal.ofReal (A₁*h) ∧ Y 2 t ≤ ENNReal.ofReal (A₂*h) ∧
        ∀ k ∈ Finset.Icc 3 (N+1), Y k t ≤ ENNReal.ofReal (highCumulantWeight ν (A₂ / wilsonWeight ν 2) K h k) := by
    have hFinite (k : ℕ) (hk : 0 < k) : Y k t ≠ ⊤ :=
      (wilsonSectorLogArityCap_real_regular p M k ⟨0,hk⟩ hL W (realMollifierDilation4_continuous ε hφ)
        (realMollifierDilation4_hasCompactSupport hε hcφ) hM hB ξ hξ hVersion A hA hAM hMom
        u m hu huRe hm₀ hG hQ hε hδ hρ hγ ha₀ hερ).2 t ⟨ht.1,ht.2.le⟩
    have hBound (k : ℕ) (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b) (hkb : (Y k t).toReal ≤ b) : Y k t ≤ ENNReal.ofReal b :=
      (ENNReal.le_ofReal_iff_toReal_le (hFinite k hk) hb).mpr hkb
    refine ⟨hBound 1 (by decide) (by positivity) (hLo' t ht).1,
      hBound 2 (by decide) (by positivity) (hLo' t ht).2,fun k hk ↦ ?_⟩
    have hPos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    apply hBound k hPos (highCumulantWeight_pos (div_pos hA₂ hW₂) hK hh k).le
    have hH := hHigh hL W (realMollifierDilation4_continuous ε hφ) (realMollifierDilation4_hasCompactSupport hε hcφ)
      hM hB ξ hξ hVersion A hA hAM hMom u m hu huS hm hG hQ N hN
      hh hA₁.le hε hερ ht.1 ht.2 ((hProduct K (le_max_left _ _)).trans hθh) hAη
      (fun j hj ↦ by simpa only [one_mul] using hUV' j (by have := (Finset.mem_Icc.mp hj).1; omega))
      (fun s hs ↦ (hLo' s ⟨hs.1,hs.2.trans_lt ht.2⟩).1)
      (fun s hs ↦ by rw [highCumulantWeight_two_normalize]; exact (hLo' s ⟨hs.1,hs.2.trans_lt ht.2⟩).2)
    exact (hH t ⟨ht.1,le_rfl⟩ k hk).le
  have hBoundClosed (k : ℕ) (hk : 0 < k) {b : ℝ} (hb : 0 ≤ b)
      (hOpen : ∀ t ∈ Ico 0 T, Y k t ≤ ENNReal.ofReal b) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Y k t ≤ ENNReal.ofReal b := by
    rcases lt_or_eq_of_le ht.2 with htT | htT
    · exact hOpen t ⟨ht.1,htT⟩
    · subst t
      exact wilsonSectorLogArityCap_terminal_le p M k ⟨0,hk⟩ hL W
        (realMollifierDilation4_continuous ε hφ) (realMollifierDilation4_hasCompactSupport hε hcφ)
        hM hB ξ hξ hVersion A hA hAM hMom u m hu huRe hm₀ hG hQ hε hδ hρ hγ ha₀ hερ hb hOpen
  refine ⟨hq,fun t ht => ⟨hBoundClosed 1 (by decide) (by positivity)
    (fun s hs => (hBefore s hs).1) t ht,
    hBoundClosed 2 (by decide) (by positivity) (fun s hs => (hBefore s hs).2.1) t ht,?_⟩⟩
  intro k hk
  have hk₀ : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  exact hBoundClosed k hk₀ (highCumulantWeight_pos (div_pos hA₂ hW₂) hK hh k).le
    (fun s hs => (hBefore s hs).2.2 k hk) t ht

set_option maxHeartbeats 2600000 in
theorem wilsonActualSectorTrajectory {p : ℕ} (hp : 2 ≤ p) {ρ γ δ c a₀ ν : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀)
    (hδSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) (hν : 2 < ν)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ Λ A₁ A₂ Aq K : ℝ, 0 < Λ ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < Aq ∧ 0 < K ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L) (hε : 0 < ε)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hM : Measurable (torusRealMollifier L (realMollifierDilation4 ε φ)))
      (hB : ∀ a, |torusRealMollifier L (realMollifierDilation4 ε φ) a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huS : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      {coupling : ℝ} (hCoupling : coupling ≠ 0) (hCouplingBound : |coupling| ≤ Λ),
      let ℓ := -Real.log ε
      let N := 2 * ⌊ℓ⌋₊ + 1
      let M := 2*N+1
      let g := coupling / Real.sqrt ℓ
      let h := g ^ 2
      let T := wilsonSectorFullEnd ε ρ γ a₀
      let huRe (i : V) := hc.trans_le (huS i)
      let hm₀ (i : V) := ha₀.trans_le (hm i)
      let K₀ (i : V) := angledConvolutionResolvent4 L (hu i) (huRe i) (m i) (hm₀ i)
      let Q (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K₀ i) g
      let G : V → ℂ[X] := fun _ ↦ monomial 1 (g : ℂ)
      let Y := wilsonSectorLogArityCap (P := P) p u m hu huRe hm₀ hε hδ ρ γ a₀ G Q M A
      wilsonBareCap A hAM hMom M K₀ g ε ≤ Aq * h ∧
        ∀ t ∈ Ico 0 T, Y 1 t ≤ ENNReal.ofReal (A₁*h) ∧ Y 2 t ≤ ENNReal.ofReal (A₂*h) ∧
          ∀ k ∈ Finset.Icc 3 (N+1), Y k t ≤ ENNReal.ofReal (highCumulantWeight ν (A₂ / wilsonWeight ν 2) K h k) := by
  obtain ⟨Λ,A₁,A₂,Aq,K,hΛ,hA₁,hA₂,hAq,hK,hTrajectory⟩ :=
    wilsonActualSectorTrajectory_growing (P := P) hp hρ hρ₁ hγ hδ hδ₁ hc hc₁ ha₀ hδSmall hν
      (c₀ := 5) (by norm_num) hφ hcφ
  refine ⟨Λ,A₁,A₂,Aq,K,hΛ,hA₁,hA₂,hAq,hK,?_⟩
  filter_upwards [hTrajectory, wilsonCutoff_eventually hρ hγ] with ε hTrajectory hCut
  intro V _ _ L _ B hL hε W hM hB ξ hξ hVersion A hA hAM hMom u m hu huS hm
    coupling hCoupling hCouplingBound ℓ N M g h T huRe hm₀ K₀ Q G Y
  have hN : 2 ≤ N := by
    have h := hCut.2.2.2.2.1
    dsimp only [N,ℓ]
    omega
  obtain ⟨hBare,hUpper⟩ := hTrajectory hL hε W hM hB ξ hξ hVersion A hA hAM hMom u m hu huS hm
    hCoupling hCouplingBound N hN (wilsonCutoff_default_le_five hCut.2.2.2.1)
  exact ⟨hBare,fun t ht => hUpper t (Ico_subset_Icc_self ht)⟩

theorem wilsonSectorLogArityCap_unitRay_eq {V : Type} {L : ℝ} [Fact (0 < L)]
    (p M k : ℕ) {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : t < wilsonFullEnd ε ρ γ)
    (m : V → ℂ) (hm : ∀ i, 0 < (m i*1).re) (G Q : V → ℂ[X]) (A : Ω → C(PAMTorus L,ℂ)) :
    wilsonSectorLogArityCap (P := P) p (fun _ => 1) m (fun _ => norm_one) (fun _ => by norm_num) hm
      hε hδ ρ γ 1 G Q M A k t =
    wilsonLogArityCap (P := P) p norm_one (by norm_num : 0 < (1:ℂ).re) m G Q M (ρ := ρ) (γ := γ) hε hδ A k t := by
  have ht' : t < wilsonSectorFullEnd ε ρ γ 1 := by simpa [wilsonSectorFullEnd] using ht
  have hSample : wilsonSectorLogSampleVertex (fun _ => 1) m (fun _ => norm_one) (fun _ => by norm_num) hm
      hε hδ ρ γ 1 G Q M A t =
      wilsonLogSampleVertex norm_one (by norm_num : 0 < (1:ℂ).re) m G Q M (ρ := ρ) (γ := γ) hε hδ A t := by
    funext i n x y ω
    rw [wilsonSectorLogSampleVertex_eq_heat (fun _ => 1) m (fun _ => norm_one) (fun _ => by norm_num) hm hε hδ ht']
    simp only [wilsonLogSampleVertex, wilsonSectorHeatTime, inv_one, Real.sqrt_one, one_mul, div_one]
  unfold wilsonSectorLogArityCap wilsonLogArityCap
  rw [hSample]

/-- The unit real ray gives the trajectory on the physical mass half-plane,
with the terminal value represented by the free resolvent. -/
theorem wilsonActualRealTrajectory_growing {p : ℕ} (hp : 2 ≤ p) {ρ γ δ ν c₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hδSmall : 2 * δ * (Real.exp (2 * γ)) ^ 2 ≤ 1 / 2) (hν : 2 < ν) (hc₀ : 0 < c₀)
    {φ : Coordinates 4 → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ Λ A₁ A₂ Aq K : ℝ, 0 < Λ ∧ 0 < A₁ ∧ 0 < A₂ ∧ 0 < Aq ∧ 0 < K ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L) (hε : 0 < ε)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hM : Measurable (torusRealMollifier L (realMollifierDilation4 ε φ)))
      (hB : ∀ a, |torusRealMollifier L (realMollifierDilation4 ε φ) a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (m : V → ℂ) (hm : ∀ i, 1 ≤ (m i*1).re)
      {coupling : ℝ} (hCoupling : coupling ≠ 0) (hCouplingBound : |coupling| ≤ Λ)
      (N : ℕ) (hN : 2 ≤ N) (hDegree : (2*(N:ℝ)+1) ≤ c₀*(-Real.log ε)),
      let ℓ := -Real.log ε
      let M := 2*N+1
      let g := coupling / Real.sqrt ℓ
      let h := g ^ 2
      let T := wilsonFullEnd ε ρ γ
      let u : V → ℂ := fun _ => 1
      let hu : ∀ i, ‖u i‖ = 1 := fun _ => norm_one
      let huRe : ∀ i, 0 < (u i).re := fun _ => by norm_num [u]
      let hm₀ (i : V) := zero_lt_one.trans_le (hm i)
      let K₀ (i : V) := angledConvolutionResolvent4 L (hu i) (huRe i) (m i) (hm₀ i)
      let Q (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K₀ i) g
      let G : V → ℂ[X] := fun _ ↦ monomial 1 (g : ℂ)
      let Y := wilsonSectorLogArityCap (P := P) p u m hu huRe hm₀ hε hδ ρ γ 1 G Q M A
      wilsonBareCap A hAM hMom M K₀ g ε ≤ Aq * h ∧
        ∀ t ∈ Icc 0 T, Y 1 t ≤ ENNReal.ofReal (A₁*h) ∧ Y 2 t ≤ ENNReal.ofReal (A₂*h) ∧
          ∀ k ∈ Finset.Icc 3 (N+1), Y k t ≤ ENNReal.ofReal (highCumulantWeight ν (A₂ / wilsonWeight ν 2) K h k) := by
  obtain ⟨Λ,A₁,A₂,Aq,K,hΛ,hA₁,hA₂,hAq,hK,hTrajectory⟩ :=
    wilsonActualSectorTrajectory_growing (P := P) hp hρ hρ₁ hγ hδ hδ₁ zero_lt_one le_rfl zero_lt_one
      (by simpa only [div_one] using hδSmall) hν hc₀ hφ hcφ
  refine ⟨Λ,A₁,A₂,Aq,K,hΛ,hA₁,hA₂,hAq,hK,?_⟩
  filter_upwards [hTrajectory] with ε hTrajectory
  intro V _ _ L _ B hL hε W hM hB ξ hξ hVersion A hA hAM hMom m hm
    coupling hCoupling hCouplingBound N hN hDegree ℓ M g h T u hu huRe hm₀ K₀ Q G Y
  have h := hTrajectory hL hε W hM hB ξ hξ hVersion A hA hAM hMom u m hu
    (fun i => by simp [u]) hm hCoupling hCouplingBound N hN hDegree
  simpa only [wilsonSectorFullEnd,Real.sqrt_one,one_mul,div_one] using h

end PAM4D
