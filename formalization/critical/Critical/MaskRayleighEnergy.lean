import Critical.MaskRayleighGraph
import Critical.TensorBase
import Critical.GapRandom

/-! Continuity and joint measurability on the moving graph-domain tests.
The reference kinetic operator need not commute with the translations.
Its relative norm bound gives continuity in the free source. -/
noncomputable section
namespace Critical.Shield.Graph
open PAM4D FixedMass MeasureTheory Screen Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type*} [MeasurableSpace Z] (b : Sample Z) (a : RealAxis.HeatSymbol)

theorem continuous_principal :
    Continuous (fun f : UnitTorusL2 => b.ref.D (ofSource f)) := by
  let T := b.ref.D.comp ofSource
  have hh (f : UnitTorusL2) : ‖T f‖ ≤ 2*‖f‖ := by
    have hu : torusFreeGenerator 1 (ofSource f) = f := by
      simpa only [bareDomainOperator,Complex.ofReal_one,sub_self,zero_smul,add_zero]
        using bare_ofSource f
    have hb := b.ref.near (ofSource f)
    rw [hu] at hb
    change ‖b.ref.D (ofSource f)‖ ≤ _
    linarith only [(norm_sub_norm_le _ _).trans hb,norm_nonneg f]
  exact (T.mkContinuous 2 hh).continuous

theorem continuous_source_level (t : ℝ) (ω : Z) :
    Continuous (fun f : UnitTorusL2 => level a (form (b.A ω)) t (ofSource f)) := by
  have hg : Continuous (fun f => (ofSource f : UnitTorusL2)) :=
    (bareGreen 1 zero_lt_one).continuous
  have ha := (continuous_principal b).add ((b.V ω).continuous.comp hg)
  have hc := (corr a t).continuous.comp hg
  exact (Complex.continuous_re.comp (ha.inner hg)).add
    (Complex.continuous_re.comp (hc.inner hg))

theorem measurable_source_level (t : ℝ) (u : UnitTorusDomain) :
    Measurable (fun ω : Z => level a (form (b.A ω)) t u) := by
  have hc : Continuous (fun v : UnitTorusL2 =>
      (⟪b.ref.D u + v,(u:UnitTorusL2)⟫_ℂ).re) :=
    Complex.continuous_re.comp ((continuous_const.add continuous_id).inner continuous_const)
  exact (hc.measurable.comp (b.meas u)).add measurable_const

theorem continuous_level (t w : ℝ) (P : ℝ → Prop) (ω : Z) (y : UnitTorus) :
    Continuous (fun f : Test w P => level a (form (b.A ω)) t (trial y f)) :=
  (continuous_source_level b a t ω).comp
    ((torusTranslationIsometry y).continuous.comp continuous_subtype_val)

theorem continuous_level_center {w : ℝ} {P : ℝ → Prop} (t : ℝ) (ω : Z) (f : Test w P) :
    Continuous (fun y : UnitTorus => level a (form (b.A ω)) t (trial y f)) :=
  (continuous_source_level b a t ω).comp (continuous_unitTorusTranslation f.val)

private theorem joint (F : Z → UnitTorus → ℝ) (hc : ∀ ω, Continuous (F ω))
    (hm : ∀ y, Measurable (fun ω => F ω y)) : Measurable (Function.uncurry F) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun y ω => F ω y) hc hm
  exact h.comp (show Measurable (@Prod.swap Z UnitTorus) from measurable_swap)

theorem measurable_level {w : ℝ} {P : ℝ → Prop} (t : ℝ) (f : Test w P) :
    Measurable (fun x : Z × UnitTorus => level a (form (b.A x.1)) t (trial x.2 f)) :=
  joint (fun ω y => level a (form (b.A ω)) t (trial y f))
    (fun ω => continuous_level_center b a t ω f)
    (fun y => measurable_source_level b a t (trial y f))

/-- Uniform lower bound for all quotients at a fixed sample. -/
theorem lower {t : ℝ} (ht : 0 < t) (ω : Z) (u : UnitTorusDomain) :
    -‖b.V ω‖*mass u ≤ level a (form (b.A ω)) t u := by
  have hv : |(⟪b.V ω (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re| ≤ ‖b.V ω‖*mass u := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [mass,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((b.V ω).le_opNorm _) (norm_nonneg _)
  have hd : 0 ≤ (⟪b.ref.D u,(u:UnitTorusL2)⟫_ℂ).re := by
    linarith only [b.ref.lower u,sq_nonneg ‖(u:UnitTorusL2)‖]
  rw [level,form,b.apply,inner_add_left,Complex.add_re,neg_mul]
  exact ((abs_le.mp hv).1.trans (le_add_of_nonneg_left hd)).trans
    (le_add_of_nonneg_right (corr_pos a ht _))

end Critical.Shield.Graph

