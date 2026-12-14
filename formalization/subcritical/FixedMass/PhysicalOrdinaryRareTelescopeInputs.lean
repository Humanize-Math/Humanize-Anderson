import FixedMass.PhysicalOrdinaryReachedWindow
import FixedMass.PhysicalGeometricTensorAtOne

/-! The shorter geometric telescope uses only intervals actually reached
before the putative failure. The probability bounds remain in their
original physical prefix laws. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3700000 in
theorem physicalOrdinaryReachedWindow_rare_telescope_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {m r₀ α L δ a B H noiseReach tailRate rareRate A zWeak z₀ z₁ T stop : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) {N cut : ℕ} (q : Fin N → ScreeningRadius) (hcut : cut < N)
    (hWindow : PhysicalOrdinaryReachedWindow P hm hr₀ hα L δ a B H noiseReach
      tailRate rareRate A zWeak z₁ T U q)
    (hPast : PhysicalOrdinaryPastRough P hm hr₀ hα L a tailRate A z₀ z₁ U q)
    (hStop : stop ≤ ((cut+1:ℕ):ℝ)*Real.log a) :
    let q' := q ∘ Fin.castLE hcut.le
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let e (j : ℕ) := if j=cut then stop else t (j+1)
    let r (v : ℝ) := r₀*Real.exp v
    let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
    (∀ j, (q j).radius = screeningRadius r₀ a (j.val+1)) ∧
    (∀ j : Fin cut, (q' j).width = B*(q' j).radius ∧ (q' j).width ≤ 8 ∧ 0 < (q' j).delta) ∧
    (∀ (j : ℕ) (hj : j ≤ cut), screeningScheduleInputReach (q' ∘ Fin.castLE hj)+noiseReach ≤ H*r (t j)) ∧
    (∀ (j : ℕ) (hj : j ≤ cut), ∀ v ∈ Icc (t j) (e j), ∀ p,
      physicalScreeningGapAt m hm (hr v) δ
        ((physicalScreeningValidOnProduct hm U (q' ∘ Fin.castLE hj)).operator p)) ∧
    (∀ (j : ℕ) (hj : j ≤ cut) (v w : ℝ), v ∈ Icc (t j) (e j) → w ∈ Icc z₀ z₁ →
      physicalOrdinaryRoughTail P L m hm hr₀ hα U (q' ∘ Fin.castLE hj) v w ≤
        A*Real.exp (-(tailRate*L*w^2))) ∧
    (∀ j : Fin cut, let q₀ := q' ∘ Fin.castLE (Nat.le_of_lt j.isLt);
      physicalScreeningProductLaw P L q₀ {p | screeningEnergy m hm (q' j)
        (physicalScreeningOnProduct m hm U q₀) p 0 < 5*(q' j).delta} ≤
      ENNReal.ofReal (Real.exp (-(rareRate*L)))) := by
  intro q' t e r hr
  have hPrefix (j : ℕ) (hj : j ≤ cut) : q' ∘ Fin.castLE hj =
      q ∘ Fin.castLE (hj.trans hcut.le) := by
    funext k
    exact congrArg q (Fin.ext rfl)
  have he (j : ℕ) : e j ≤ t (j+1) := by
    by_cases hj : j=cut
    · subst j
      exact (if_pos rfl).le.trans hStop
    · exact (if_neg hj).le
  refine ⟨fun j ↦ (hWindow.stage_geometry j).1,fun j ↦ (hWindow.stage_geometry (Fin.castLE hcut.le j)).2,
    ?_,?_,?_,?_⟩
  · intro j hj
    rw [hPrefix j hj]
    exact hWindow.input_reach j (hj.trans hcut.le)
  · intro j hj v hv p
    have hjN : j < N := hj.trans_lt hcut
    rw [hPrefix j hj]
    exact hWindow.gap j hjN.le v ⟨hv.1,(hv.2.trans (he j)).trans_eq (if_neg hjN.ne).symm⟩ p
  · intro j hj v w hv hw
    have hjN : j < N := hj.trans_lt hcut
    rw [hPrefix j hj]
    exact hPast j hjN v w ⟨hv.1,hv.2.trans (he j)⟩ hw
  · intro j q₀
    change physicalScreeningProductLaw P L (q' ∘ Fin.castLE j.isLt.le) _ ≤ _
    rw [hPrefix j.val j.isLt.le]
    exact hWindow.activation (Fin.castLE hcut.le j)

end FixedMass
