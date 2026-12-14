import FixedMass.PhysicalNonlinearEarlyPointTail
import FixedMass.PhysicalNonlinearPointClockLaw

/-! The screened early point estimate on every pair uses the two
actual prefixes of the full marked configuration. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem eventually_measure_physicalNonlinearEarlyPointSuffix_full_rate
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ strength c₀ J H₀ g δrate : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hc₀ : 0 < c₀) (hJ : 0 < J) (hH₀ : 0 ≤ H₀)
    (hg : 16 ≤ g) (hδrate : 0 < δrate) {a₀ : ℝ} (ha₀ : 1 < a₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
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
      b (Fin.last n) ≤ physicalNonlinearPointSplitTime u →
      let R := r₀*Real.exp u
      let hR := mul_pos hr₀ (Real.exp_pos u)
      ∀ [Fact (0 < (1:ℝ)/R)], 2*Real.sqrt α ≤ 1/R →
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
      ∀ x y : UnitTorus,
        let hθ := mul_pos hα (sq_pos_of_pos hR)
        let j (i : Bool) := if i then ℓ+n else ℓ
        let hj (i : Bool) : j i ≤ N := by cases i <;> simp only [j,Bool.false_eq_true,if_false,if_true] <;> omega
        let s (i : Bool) := if i then b (Fin.last n) else a 0
        let V (i : Bool) (p : Ω × (Fin N → UnitTorusCandidate)) :=
          R^6*(physicalHeatSmoothedKernel hθ
            (ordinaryEffectivePath hm r₀ ((physicalScreeningOnSchedulePrefix m hm U q (hj i)).operator) (s i) p) (x,y)).re
        let M := (1+|Real.log c₀|+20+|Real.log strength|+1/2)*(1+Real.log L)
        μ.real {p | 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
          (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
          < |centeredKernelStatistic μ (V true) p-centeredKernelStatistic μ (V false) p|} ≤
            ((n:ℝ)+1)*(8*Real.exp (-(J*L*z^2))) := by
  obtain ⟨C,hC,D,hD,hEarly⟩ := eventually_measure_physicalNonlinearEarlyPointSuffix_rate hm hδ hα hα' hc hA hz₁
    hstrength hc₀ hJ hH₀ hg hδrate ha₀ hk₀ φ W
  refine ⟨C,hC,D,hD,?_⟩
  filter_upwards [hEarly] with L hEarly
  intro N ℓ n hN B ε r₀ z u hB hε hr₀ hz hz₁' hLower hLower₁ counterterm q hQ q'
    a b ha hb hLen hCut hSplit R hR _ hPer η hAnchor U ν μ U' ρ hGeo hPost hWhole hBefore hAfter x y hθ j hj s V M
  have hQ' (i : Fin (ℓ+n)) : (q' i).radius = screeningRadius r₀ a₀ (i.val+1) := hQ (Fin.castLE hN i)
  let e := 2*C*(((n:ℝ)+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
    (D+48*Real.exp 1)*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)
  have hAnchored := hEarly hB hε hr₀ hz hz₁' hLower hLower₁ counterterm q' hQ' a b ha hb hLen hCut hSplit
    hPer hAnchor hGeo hPost hWhole hBefore hAfter (y-x)
  have hTrans := measureReal_centered_physicalClockPointDifference_translate (R := R)
    hm hB hε hθ hr₀ φ W strength counterterm L q j hj s x y e
  have hPull := measureReal_centered_physicalEarlyPointSuffix_eq_prefix (P := P)
    (e := n) hN hm hr₀ hθ U q L (a 0) (b (Fin.last n)) R e 0 (y-x)
  exact hTrans.trans_le (hPull.trans_le hAnchored)

end FixedMass
