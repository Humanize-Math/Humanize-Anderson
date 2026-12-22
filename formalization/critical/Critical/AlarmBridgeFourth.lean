import Critical.AlarmBridgeHeat
import Critical.AlarmBridgePrice

/-! No assumption on a fourth moment of the unsmoothed response is
needed. The weighted local L² estimate suffices on every layer. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Method Method.MeanPath
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance alarmBridgeFourthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {t n β N τ C D A H : ℝ}


theorem expected_fourth (hb : 0 < β) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ {t n : ℝ} (ht : 0 < t) (hn : 0 < n), t/n^2 ≤ 1 → n ≤ N →
      Real.exp (-3*N) ≤ t → ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
        [IsProbabilityMeasure μ] {u : Z → UnitTorusL2}, Measurable u →
      (∀ z, ‖u z‖ ≤ C) → GoodRMS μ u t β N →
      TerminalFourth μ (fun z => Sync.heat ht hn (u z)) (fourthFee β N) := by
  obtain ⟨D,hD,h⟩ := heat_rms
  filter_upwards [fourth_budget hb hD C] with N hN
  intro t n ht hn hu hl ht' Z mZ μ hμ u hm hc hr
  obtain ⟨E,he,hp,hs⟩ := hr
  let f (z : Z) := fourth (Sync.heat ht hn (u z))
  let A := (D*n^4+25^4*Real.exp (β*N/200))^2*C^2
  let R := ((D*n^4+25^4*C^2)/t)^2*C^2
  have hf : Measurable f :=
    (Screen.CutHeat.continuous_fourth (div_pos ht (sq_pos_of_pos hn))
      (χ_measurable t) (χ_range t)).measurable.comp hm
  have hi (z : Z) : f z ≤ R :=
    (heat_fourth_le ht hn _ (hc z) (Maximal.crude h ht hn hu (u z) (hc z))).2
  have hj : Integrable f μ := by
    refine (integrable_const R).mono' hf.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f z from integral_nonneg fun _ => by positivity)]
    exact hi z
  refine ⟨.of_forall (fun z => heat_fourth_int ht hn hu _),hj,?_⟩
  let G := E.indicator (fun _ => R)
  have hg : Integrable G μ := (integrable_const _).indicator he
  have hh (z : Z) : f z ≤ A + G z := by
    by_cases hz : z ∈ E
    · rw [show G z = R from indicator_of_mem hz _]
      exact (hi z).trans (le_add_of_nonneg_left (by unfold A; positivity))
    rw [show G z = 0 from indicator_of_not_mem hz _,add_zero]
    exact (heat_fourth_le ht hn _ (hc z) (h ht hn hu (u z) (hs z hz))).2
  refine (integral_mono hj ((integrable_const A).add hg) hh).trans ?_
  change (∫ z, A + G z ∂μ) ≤ _
  rw [integral_add (integrable_const A) hg,integral_const,measureReal_univ_eq_one,one_smul]
  unfold G
  rw [integral_indicator_const _ he,smul_eq_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (by unfold R; positivity))).trans
    (hN hn hl ht')

omit [IsProbabilityMeasure μ] in
theorem rescale_fourth {u : Z → UnitTorusL2} {k : ℝ} (h : TerminalFourth μ u H) :
    TerminalFourth μ (fun z => (k:ℂ) • u z) (k^2*H) := by
  have he (z : Z) :
      (fun x => ‖((k:ℂ) • u z) x‖^4) =ᵐ[ν₀] (fun x => k^4*‖u z x‖^4) := by
    filter_upwards [Lp.coeFn_smul (k:ℂ) (u z)] with x hx
    rw [hx,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      show |k|^4 = k^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul]]
  have hf : (fun z => fourth ((k:ℂ) • u z)) = (fun z => k^4*fourth (u z)) := by
    funext z
    unfold fourth
    rw [integral_congr_ae (he z),integral_const_mul]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.spatial] with z hz
    exact (hz.const_mul _).congr (he z).symm
  · rw [hf]
    exact h.random.const_mul _
  · rw [hf,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h.high (by positivity : 0 ≤ k^4)).trans_eq (by ring)

end Critical.Shield.Reset

