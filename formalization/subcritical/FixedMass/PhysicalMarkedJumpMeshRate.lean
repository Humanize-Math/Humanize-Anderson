import FixedMass.PhysicalMarkedJumpMeshBound
import FixedMass.PhysicalNonlinearMeshRates

/-! The centered actual marked jump has the v9 §6 one-increment rate,
with fourth-order cell weights and second-order size after aggregation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalMarkedLastJumpPairing_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α B d c₀ J H₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 16 ≤ B) (hd : 0 < d) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {N n : ℕ} (hN₀ : 0 < N) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r : ℝ} [Fact (0 < (1 : ℝ)/r)],
      (hBinit : 0 ≤ Binit) → (hε : 0 < ε) → (0 < r) →
      ∀ (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let ρ := (q (Fin.last n)).radius
      let hρ := (q (Fin.last n)).radius_pos
      [Fact (0 < (1 : ℝ)/ρ)] →
      ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ ρ → c₀*L^(-(20:ℝ)) ≤ ρ/r →
      screeningScheduleInputReach q+ε*φ.radius ≤ H₀*ρ →
      (q (Fin.last n)).width = B*ρ → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hBinit strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          ω x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U₀.operator p)) →
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U₁.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {H : ℝ}, 0 < H →
      (∀ x y, ‖ψ (x,y)‖ ≤ (H/r^4)*coarsePolynomialWeight r x) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Q := physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
      let Z := centeredKernelStatistic μ (physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ univ)
      let qRel := ρ/r
      let u := 1+|Real.log qRel|
      μ.real {p | C*H*(u^4*qRel^2+qRel^3) < |Z p|} ≤ 4*Real.exp (-(J*L)) := by
  obtain ⟨B₀,B₁,γ,hB₀,hB₁,hγ,hMesh⟩ :=
    exists_measure_physicalMarkedLastJumpPairing_abs_gt_le (P := P) hm hδ hα hB hd
  obtain ⟨D₀,hD₀,hWeight⟩ := exists_coarseMeshWeight_scaled_sums_le
  let k := 32*Real.pi+5/γ
  have hk : 0 < k := by dsimp only [k]; positivity
  have hγk : 5 ≤ γ*k := by
    dsimp only [k]
    rw [mul_add,show γ*(5/γ) = 5 by field_simp [hγ.ne']]
    exact le_add_of_nonneg_left (by positivity)
  let Dp := (8*(k+H₀)+3)^4
  let Du := 1+|Real.log c₀|+20
  let V₀ := (3:ℝ)^6*D₀
  let cabs := 16*Real.exp 5
  let C₁ := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*B₁*Real.sqrt (V₀*(J+1))
  let C₂ := 8*cabs*B₁*(3:ℝ)^6*(J+1)
  let C₃ := B₀*D₀
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁,cabs]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂,cabs]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  refine ⟨Dp*(C₁+C₂)+C₃,by positivity,?_⟩
  have hDecay : Tendsto (fun L : ℝ => (Dp*Du^4)*L^4*Real.exp (-L)) atTop (𝓝 0) := by
    simpa only [← mul_assoc,mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (Dp*Du^4)
  filter_upwards [eventually_ge_atTop (1:ℝ),hDecay.eventually (Iio_mem_nhds zero_lt_one)] with L hL hLogPal
  intro N n hN₀ φ W Binit ε r _ hBinit hε hr strength counterterm q ρ hρ _ hρr h₁ hπ hTime
    hNlow hNhi hLower hReach hWidth hSmall hδ' μ U hRare U₀ U₁ hGap₀ hGap₁ ψ H hH hψ ht Q Z qRel u
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < qRel := div_pos hρ hr
  have hq₁ : qRel ≤ 1 := (div_le_one hr).2 hρr
  have hu : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg _)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  let R := k*u*ρ
  let M := R+screeningScheduleInputReach q
  have hM : 0 ≤ M := by
    have h : 0 ≤ screeningScheduleInputReach q := Finset.sum_nonneg fun i _ ↦ (q i).inputReach_nonneg
    exact add_nonneg (by dsimp only [R]; positivity) h
  have hRadius : ρ ≤ R/(32*Real.pi) := by
    have hK : 32*Real.pi ≤ k := le_add_of_nonneg_right (by positivity)
    apply (le_div_iff₀ (by positivity)).2
    refine (mul_le_mul_of_nonneg_left (hK.trans (le_mul_of_one_le_right hk.le hu)) hρ.le).trans_eq ?_
    dsimp only [R]
    ring
  have hM' : M+ε*φ.radius ≤ (k*u+H₀)*ρ := by
    dsimp only [M,R]
    linarith only [hReach,show (k*u+H₀)*ρ = k*u*ρ+H₀*ρ by ring]
  obtain ⟨hColour,hPal⟩ := nonlinear_logPalette_ceil_bounds hN₀ hρ
    (show 0 ≤ M+ε*φ.radius by have := φ.radius_nonneg; positivity) hk.le hH₀ hu hNlow hM'
  let b := ⌈2*(N : ℝ)*(M+ε*φ.radius)⌉₊
  let pal : ℝ := ((2*b+1)^4 : ℕ)
  have hPal' : pal ≤ Dp*u^4 := hPal
  have hPal₀ : 0 ≤ pal := by dsimp only [pal]; positivity
  have hqLog := nonlinear_abs_log_le_of_lower_power hL hc₀ (by norm_num : (0:ℝ) ≤ 20) hLower hq₁
  have hUlog : u ≤ Du*L := by
    have hLog := Real.log_le_sub_one_of_pos hL₀
    have hMul := mul_le_mul_of_nonneg_left (show 1+Real.log L ≤ L by linarith only [hLog])
      (show 0 ≤ |Real.log c₀|+20 by positivity)
    change 1+|Real.log (ρ/r)| ≤ (1+|Real.log c₀|+20)*L
    nlinarith only [hqLog,hMul,hL]
  have hCount : pal ≤ Real.exp L := by
    refine hPal'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀ hUlog 4) (by positivity)).trans ?_)
    have h : (Dp*Du^4)*L^4*Real.exp (-L) < 1 := hLogPal
    rw [Real.exp_neg,← div_eq_mul_inv] at h
    have h' := (div_lt_iff₀ (Real.exp_pos L)).1 h
    rw [one_mul] at h'
    exact (by rw [mul_pow]; simpa only [mul_assoc] using h'.le)
  let τ := (J+1)*L
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let v := qRel^8*(∑ i, coarseMeshWeight N r i^2)
  let D := B₁*H/L
  let E := H*B₀*qRel^4*(∑ i, coarseMeshWeight N r i)*Real.exp (-(γ*(R/ρ)))
  let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*D*Real.sqrt (v*τ) +
    8*cabs*D*((3:ℝ)^6*qRel^4)*τ
  have ha₀ : 0 ≤ a := by dsimp only [a,D,cabs]; positivity
  obtain ⟨hS,hV⟩ := hWeight hN₀ hr hρ hρr hNlow hNhi
  have hBern : μ.real {p | pal*a+E < |Z p|} ≤ 4*pal*Real.exp (-τ) :=
    hMesh (N := N) (n := n) (b := b) hN₀ φ W (R := R) (M := M) (L := L) hBinit hε hr hL hM hColour
      strength counterterm q le_rfl hρr h₁ hπ hTime hRadius hNlow hNhi hWidth hSmall hδ' hRare hGap₀ hGap₁ ψ hH hτ hψ
  have hSQ : Real.sqrt (v*τ) ≤ Real.sqrt (V₀*(J+1))*qRel^2*L := by
    have hV' : v ≤ V₀*qRel^4 := by
      dsimp only [v]
      have h := mul_le_mul_of_nonneg_left hV (pow_nonneg hq.le 4)
      refine (le_of_eq ?_).trans (h.trans_eq (mul_comm _ _))
      ring
    have hL₂ : L ≤ L^2 := by
      simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hL hL₀.le
    have hProd : v*τ ≤ (V₀*(J+1))*qRel^4*L^2 := by
      calc
        _ ≤ (V₀*qRel^4)*τ := mul_le_mul_of_nonneg_right hV' hτ.le
        _ = (V₀*(J+1))*qRel^4*L := by dsimp only [τ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL₂ (by dsimp only [V₀]; positivity)
    refine (Real.sqrt_le_sqrt hProd).trans_eq ?_
    rw [Real.sqrt_mul (show 0 ≤ V₀*(J+1)*qRel^4 by dsimp only [V₀]; positivity),
      Real.sqrt_mul (show 0 ≤ V₀*(J+1) by dsimp only [V₀]; positivity),
      show qRel^4 = (qRel^2)^2 by ring,Real.sqrt_sq (sq_nonneg qRel),Real.sqrt_sq hL₀.le]
  have hQ : qRel^4 ≤ qRel^2 := by
    calc
      qRel^4 = qRel^2*qRel^2 := by ring
      _ ≤ qRel^2*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq₁) (sq_nonneg _)
      _ = qRel^2 := mul_one _
  have hAB : a ≤ H*(C₁+C₂)*qRel^2 := by
    dsimp only [a]
    have h₁ := mul_le_mul_of_nonneg_left hSQ (show 0 ≤ (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*D by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ (show 0 ≤ 8*cabs*D*(3:ℝ)^6 by positivity)) hτ.le
    refine (add_le_add h₁ ((le_of_eq (by ring)).trans h₂)).trans_eq ?_
    dsimp only [D,C₁,C₂,τ]
    field_simp [hL₀.ne']
    ring
  have hE : E ≤ H*C₃*qRel^3 := by
    have hRad : R/ρ = k*u := mul_div_cancel_right₀ _ hρ.ne'
    have hExp : Real.exp (-(γ*(R/ρ))) ≤ qRel^3 := by
      rw [hRad]
      have h := nonlinear_locality_exponential_le hq hq₁ (show (0:ℝ) < 1 by norm_num) le_rfl hγk
      simp only [Real.log_one,abs_zero,add_zero,one_pow,one_mul] at h
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg qRel)
      rw [show qRel⁻¹^2*Real.exp (-γ*(k*u))*qRel^2 = Real.exp (-(γ*(k*u))) by field_simp [hq.ne']] at h'
      exact h'.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hq.le hq₁) (pow_nonneg hq.le 3))
    dsimp only [E,C₃]
    calc
      _ = (H*B₀)*(qRel^4*(∑ i,coarseMeshWeight N r i)*Real.exp (-(γ*(R/ρ)))) := by ring
      _ ≤ H*B₀*(D₀*qRel^3) := mul_le_mul_of_nonneg_left
        (mul_le_mul hS hExp (Real.exp_nonneg _) hD₀) (by positivity)
      _ = _ := by ring
  have hTotal : pal*a+E ≤ (Dp*(C₁+C₂)+C₃)*H*(u^4*qRel^2+qRel^3) := by
    have h := add_le_add (mul_le_mul hPal' hAB ha₀ (by positivity)) hE
    dsimp only [Dp] at h ⊢
    nlinarith only [h,mul_nonneg (mul_nonneg hC₃ hH.le) (mul_nonneg (pow_nonneg hu₀ 4) (sq_nonneg qRel)),
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (8*(k+H₀)+3)^4) (add_nonneg hC₁ hC₂)) hH.le)
        (pow_nonneg hq.le 3)]
  have hSub : {p | (Dp*(C₁+C₂)+C₃)*H*(u^4*qRel^2+qRel^3) < |Z p|} ⊆
      {p | pal*a+E < |Z p|} := by
    intro p hp
    exact mem_setOf.2 (hTotal.trans_lt (mem_setOf.1 hp))
  refine (measureReal_mono (μ := μ) hSub).trans (hBern.trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by norm_num : (0:ℝ) ≤ 4))
    (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp only [τ]
  ring

end FixedMass
