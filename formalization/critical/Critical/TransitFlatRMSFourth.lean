import Critical.JointInput
import Critical.AnnulusRateRMS

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Method Method.MeanPath
open scoped FixedMass InnerProductSpace Topology
local instance edgeFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance edgeFourthVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance edgeFourthSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {t n β A L H : ℝ} {u : Z → UnitTorusL2}
local notation "ν" => (volume : Measure UnitTorus)

private theorem fourth_le {v : UnitTorusL2} (hv : ∀ᵐ x ∂ν, ‖v x‖ ≤ L) :
    Integrable (fun x => ‖v x‖^4) ν ∧ fourth v ≤ L^4 := by
  have hh : ∀ᵐ x ∂ν, ‖v x‖^4 ≤ L^4 :=
    hv.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx _
  have hi : Integrable (fun x => ‖v x‖^4) ν := by
    refine (integrable_const (L^4)).mono' ((Lp.memLp v).1.norm.pow 4) ?_
    filter_upwards [hh] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  exact ⟨hi,(integral_mono_ae hi (integrable_const _) hh).trans_eq (by simp)⟩

private theorem fourth_exception {E : Set Z} {D P S : ℝ}
    (he : MeasurableSet E) (hm : Measurable (fun z => fourth (u z)))
    (hs : μ.real E ≤ S) (hd : ∀ z, ∀ᵐ x ∂ν, ‖u z x‖ ≤ D)
    (hp : ∀ z ∉ E, ∀ᵐ x ∂ν, ‖u z x‖ ≤ P)
    (hh : P^4 + S*D^4 ≤ H^2) : TerminalFourth μ u H := by
  have hr : Integrable (fun z => fourth (u z)) μ := by
    refine (integrable_const (D^4)).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ fourth (u z) from integral_nonneg fun _ => by positivity)]
    exact (fourth_le (hd z)).2
  refine ⟨.of_forall fun z => (fourth_le (hd z)).1,hr,?_⟩
  have hi := (integrable_const (μ:=μ) (D^4)).indicator he
  refine (integral_mono hr ((integrable_const (P^4)).add hi) ?_).trans ?_
  · intro z
    rw [Pi.add_apply]
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact (fourth_le (hd z)).2.trans (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_not_mem hz,add_zero]
    exact (fourth_le (hp z hz)).2
  rw [integral_add' (integrable_const _) hi,integral_const,measureReal_univ_eq_one,one_smul,
    integral_indicator_const _ he,smul_eq_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity))).trans hh

theorem GoodRMS.smoothed_fourth (hr : GoodRMS μ u t β A)
    (ht : 0 < t) (hn : 0 < n) (hu : t/n^2 ≤ 1) (hm : Measurable u)
    (hb : ∀ z, ‖u z‖ ≤ L)
    (hh : (heat_rms.choose*n^4+25^4*Real.exp (β*A/200))^4 +
      Real.exp (-8*A)*(heat_rms.choose*n^4+L^2/t^2)^4 ≤ H^2) :
    TerminalFourth μ (fun z => Sync.heat ht hn (u z)) H := by
  obtain ⟨E,he,hp,hs⟩ := hr
  have hc := heat_rms.choose_spec.2 ht hn hu
  refine fourth_exception he ((Screen.CutHeat.continuous_fourth
    (div_pos ht (sq_pos_of_pos hn)) (χ_measurable t) (χ_range t)).measurable.comp hm)
    hp ?_ (fun z hz => hc (u z) (hs z hz)) hh
  intro z
  have hd : ∀ x, (∫ y in Metric.ball x (Real.sqrt t), ‖u z y‖^2 ∂ν) ≤
      (25*Real.sqrt t)^4*(L^2/(25*Real.sqrt t)^4) := by
    intro x
    rw [mul_div_cancel₀ _ (by positivity : (25*Real.sqrt t)^4 ≠ 0),
      ← restrictedTorusL2_norm_sq measurableSet_ball]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_restrictedTorusL2_le_global _ _ _).trans (hb z)) 2
  have h₀ : 25^4*(L^2/(25*Real.sqrt t)^4) = L^2/t^2 := by
    rw [mul_pow,show Real.sqrt t^4 = t^2 by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt ht.le]]
    field_simp
    ring
  simpa only [h₀] using hc (u z) hd

end Critical.Shield.Reset
