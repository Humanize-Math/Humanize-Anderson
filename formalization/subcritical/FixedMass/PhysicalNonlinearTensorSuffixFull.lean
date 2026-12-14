import FixedMass.PhysicalNonlinearTensorSuffixPullback

/-! The mixed tensor remainder on the original full marked sample. -/
open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalNonlinearTensorSuffix_full_rate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ strength c₀ J H₀ g δrate : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀)
    (hg : 16 ≤ g) (hδrate : 0 < δrate) {Btest a₀ : ℝ} (hBtest : 0 < Btest) (ha₀ : 1 < a₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {N ℓ n : ℕ} (hN : ℓ+n ≤ N) {B ε r₀ z u : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hr₀ : 0 < r₀),
    0 < z → z ≤ 1 → roughThreshold strength L k₀ ≤ z → roughThreshold strength L k₀ ≤ z₁ →
    ∀ (counterterm : ℝ) (q : Fin N → ScreeningRadius),
      (∀ i, (q i).radius = screeningRadius r₀ a₀ (i.val+1)) →
      let q' := q ∘ Fin.castLE hN
      ∀ (a b : Fin (n+1) → ℝ), Monotone a → (∀ i : Fin n, b i.castSucc = a i.succ) →
      (∀ i, a i ≤ b i ∧ b i-a i ≤ Real.log (4/3)) →
      (∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q' (Fin.natAdd ℓ i)).radius^2) →
      b (Fin.last n) ≤ u →
      let R := r₀*Real.exp u
      ∀ [Fact (0 < (1:ℝ)/R)],
      let η := (r₀*Real.exp (b (Fin.last n)))/R
      screeningRadius r₀ a₀ (ℓ+n)/R ≤ η →
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let ν := physicalScreeningProductLaw P L q'
      let μ := physicalScreeningProductLaw P L q
      let U' := physicalScreeningSuffixSection m hm U q'
      let ρ (i : Fin (n+1)) := r₀*Real.exp (b i)
      (∀ i, c₀*L^(-(20:ℝ)) ≤ ρ i/R ∧ ρ i ≤ 1/2 ∧ 2*Real.pi*ρ i ≤ 1 ∧ 4*(α*(ρ i)^2) ≤ 1) →
      (∀ i : Fin (n+1), ∀ᵐ p ∂ν, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (a i))) δ ((U' i).operator p)) →
      (∀ i : Fin (n+1), ∀ᵐ p ∂ν, ∀ v ∈ Icc (a i) (b i),
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i).operator p)) →
      (∀ (i : Fin (n+1)),
        let h := Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) ℓ
        let q'' := q' ∘ Fin.castLE h
        let ν' := physicalScreeningProductLaw P L q''
        let V := physicalScreeningOnProduct m hm U q''
        screeningScheduleInputReach q''+ε*φ.radius ≤ H₀*ρ i ∧
        ∀ v ∈ Ioc (a i) (b i), ∀ (x : UnitTorus) (t : ℝ), t ∈ Icc (roughThreshold strength L k₀) z₁ →
          ν' (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos v))))
            (r₀*Real.exp v) t (ordinaryEffectivePath hm r₀ V.operator v) x)ᶜ ≤
              ENNReal.ofReal (A*Real.exp (-(c*L*t^2)))) →
      (∀ i : Fin n,
        let u := physicalStagePrefix q' (Fin.natAdd ℓ i)
        let j := u (Fin.last (Fin.natAdd ℓ i).val)
        let ρ' := j.radius
        let ν' := physicalScreeningProductLaw P L u
        let U₀ := physicalScreeningPrefixSection m hm U u
        let U₁ := physicalScreeningOnProduct m hm U u
        screeningScheduleInputReach u+ε*φ.radius ≤ H₀*ρ' ∧
        j.width = g*ρ' ∧ j.width ≤ 8 ∧ 0 < j.delta ∧
        (∀ x, physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
          {ω | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) ω x <
            5*j.delta} ≤ ENNReal.ofReal (Real.exp (-(δrate*L)))) ∧
        (∀ᵐ ω ∂ν', physicalScreeningGapAt m hm j.radius_pos δ (U₀.operator ω)) ∧
        (∀ᵐ ω ∂ν', physicalScreeningGapAt m hm j.radius_pos δ (U₁.operator ω))) →
      ∀ {I : Type} [Fintype I] (δ₀ : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
        (hs : ∀ i, α*cutoffTime r₀ (b (Fin.last n)) ≤ s i)
        (ht : ∀ i, α*cutoffTime r₀ (b (Fin.last n)) ≤ t i),
        (∀ v ≤ b (Fin.last n), ∀ x y, ‖physicalResidualTensorTest δ₀ f k s t (α*cutoffTime r₀ v) (x,y)‖ ≤
          (Btest/R^2)*coarsePolynomialWeight R x) →
        let G := physicalMixedHeatTensorFunctional δ₀ f k s t
          (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (hs i))
          (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (ht i))
        let j (i : Bool) := if i then ℓ+n else ℓ
        let hj (i : Bool) : j i ≤ N := by cases i <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
        let s₀ (i : Bool) := if i then b (Fin.last n) else a 0
        let V (i : Bool) (p : Ω × (Fin N → UnitTorusCandidate)) :=
          G (ordinaryEffectivePath hm r₀ ((physicalScreeningOnSchedulePrefix m hm U q (hj i)).operator) (s₀ i) p)
        let M := (1+|Real.log c₀|+20+|Real.log strength|+1/2)*(1+Real.log L)
        (n:ℝ) ≤ 1+(|Real.log c₀|+20*Real.log L)/Real.log a₀ ∧
        μ.real {p | 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
          (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
          < |centeredKernelStatistic μ (V true) p-centeredKernelStatistic μ (V false) p|} ≤
            ((n:ℝ)+1)*(8*Real.exp (-(J*L*z^2))) := by
  obtain ⟨C,hC,D,hD,hEarly⟩ := eventually_measure_physicalNonlinearTensorSuffix_rate hm hδ hα hα' hc hA hz₁
    hstrength hc₀ hJ hH₀ hg hδrate hBtest ha₀ hk₀ φ W
  refine ⟨C,hC,D,hD,?_⟩
  filter_upwards [hEarly] with L hEarly
  intro N ℓ n hN B ε r₀ z u hB hε hr₀ hz hz₁' hLower hLower₁ counterterm q hQ q'
    a b ha hb hLen hCut hSplit R _ η hAnchor U ν μ U' ρ hGeo hPost hWhole hBefore hAfter
    I _ δ₀ f k s t hs ht hTest G j hj s₀ V M
  have hQ' (i : Fin (ℓ+n)) : (q' i).radius = screeningRadius r₀ a₀ (i.val+1) := hQ (Fin.castLE hN i)
  let e := 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
    (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
  have hCore := hEarly hB hε hr₀ hz hz₁' hLower hLower₁ counterterm q' hQ' a b ha hb hLen hCut hSplit
    hAnchor hGeo hPost hWhole hBefore hAfter δ₀ f k s t hs ht hTest
  have hPull := measureReal_centered_physicalTensorSuffix_eq_prefix (P := P)
    (e := n) hN hm hr₀ U q L (a 0) (b (Fin.last n)) e δ₀ f k s t
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (hs i))
      (fun i ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le.trans (ht i))
  refine ⟨hCore.1,?_⟩
  simpa only [V,j,s₀,Bool.false_eq_true,if_false,if_pos rfl,Fin.val_last,Fin.val_zero,Nat.add_zero]
    using hPull.trans_le hCore.2

end FixedMass
