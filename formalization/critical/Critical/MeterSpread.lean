import Critical.MeterChord

/-! The density convolution as an integral with values in continuous
functions. A uniform bound on the scalar quotients gives convergence
of the integrated derivative in the supremum norm. -/
noncomputable section
namespace Critical.Shield.Density
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
variable (d : Density) {w : ℝ} (hw : 0 < w)
    {Z : Type} [MeasurableSpace Z] {a b : ℕ → Choice Z} {c : Choice Z}

def sectionAt (y : UnitTorus) : C(UnitTorus,ℝ) :=
  ⟨fun x => d.ρ hw (x,y),(d.continuous hw).comp (continuous_id.prodMk continuous_const)⟩

private theorem bounded (y : UnitTorus) : ‖d.sectionAt hw y‖ ≤ ‖d.kernel hw‖ := by
  apply ContinuousMap.norm_le _ (norm_nonneg _) |>.mpr
  intro x
  exact (d.kernel hw).norm_coe_le_norm (x-y)

private theorem test_cont : Continuous (d.sectionAt hw) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (d.continuous hw).comp continuous_swap

def spread (F : UnitTorus → ℝ) : C(UnitTorus,ℝ) :=
  ∫ y, F y • d.sectionAt hw y ∂(volume : Measure UnitTorus)

private theorem field_integrable (c : Choice Z) (z : Z) :
    Integrable (fun y => c.F z y • d.sectionAt hw y) (volume : Measure UnitTorus) := by
  have hh : Measurable (c.F z) := c.measurable.comp measurable_prodMk_left
  refine (integrable_const ‖d.kernel hw‖).mono'
    (hh.aestronglyMeasurable.smul (d.test_cont hw).aestronglyMeasurable) (.of_forall fun y => ?_)
  refine (norm_smul_le (c.F z y) (d.sectionAt hw y)).trans ?_
  rw [Real.norm_of_nonneg (c.range z y).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c.range z y).2).trans (d.bounded hw y)

theorem spread_eq (c : Choice Z) (z : Z) (x : UnitTorus) :
    d.spread hw (c.F z) x = c.smooth d hw z x := by
  change ContinuousMap.evalCLM ℝ x (d.spread hw (c.F z)) = _
  rw [spread,← (ContinuousMap.evalCLM ℝ x).integral_comp_comm (d.field_integrable hw c z)]
  apply integral_congr_ae
  exact .of_forall fun y => mul_comm _ _

private theorem value_limit {a : ℕ → Choice Z} (z : Z)
    (h : ∀ y, Tendsto (fun n => (a n).F z y) atTop (𝓝 (c.F z y))) :
    Tendsto (fun n => d.spread hw ((a n).F z)) atTop (𝓝 (d.spread hw (c.F z))) := by
  unfold spread
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖d.kernel hw‖)
    (.of_forall fun n => (d.field_integrable hw (a n) z).aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun y => (h y).smul tendsto_const_nhds)
  refine .of_forall fun n => .of_forall fun y => ?_
  refine (norm_smul_le ((a n).F z y) (d.sectionAt hw y)).trans ?_
  rw [Real.norm_of_nonneg ((a n).range z y).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((a n).range z y).2).trans (d.bounded hw y)

theorem spread_chord {θ : ℕ → ℝ} {D : UnitTorus → ℝ} {K : ℝ}
    (z : Z) (ht : ∀ᶠ n in atTop, θ n ≠ 0)
    (ha : ∀ y, Tendsto (fun n => (a n).F z y) atTop (𝓝 (c.F z y)))
    (hb : ∀ y, Tendsto (fun n => (b n).F z y) atTop (𝓝 (c.F z y)))
    (hq : ∀ y, Tendsto (fun n => (θ n)⁻¹ • ((a n).F z y-(b n).F z y)) atTop (𝓝 (D y)))
    (hk : ∀ᶠ n in atTop, ∀ y, |(a n).F z y - (b n).F z y| ≤ |θ n| * K) :
    Chord θ (fun n => d.spread hw ((a n).F z)) (fun n => d.spread hw ((b n).F z))
      (d.spread hw (c.F z)) (d.spread hw D) := by
  refine ⟨ht,d.value_limit hw z ha,d.value_limit hw z hb,?_⟩
  let F (n : ℕ) (y : UnitTorus) :=
    (θ n)⁻¹ • ((a n).F z y • d.sectionAt hw y - (b n).F z y • d.sectionAt hw y)
  have he (n : ℕ) : Integrable (F n) volume :=
    ((d.field_integrable hw (a n) z).sub (d.field_integrable hw (b n) z)).smul ((θ n)⁻¹)
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun y => D y • d.sectionAt hw y) (fun _ => K*‖d.kernel hw‖)
    (.of_forall fun n => (he n).aestronglyMeasurable) ?_ (integrable_const _) ?_).congr
    (fun n => ?_)
  · filter_upwards [ht,hk] with n hn hm
    refine .of_forall fun y => ?_
    unfold F
    rw [← sub_smul,smul_smul]
    refine (norm_smul_le _ (d.sectionAt hw y)).trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_inv]
    exact mul_le_mul ((inv_mul_le_iff₀ (abs_pos.mpr hn)).mpr (hm y)) (d.bounded hw y)
      (norm_nonneg _) (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hm y)) (abs_pos.mpr hn))
  · refine .of_forall fun y => ?_
    apply ((hq y).smul (tendsto_const_nhds (x := d.sectionAt hw y))).congr
    intro n
    unfold F
    rw [smul_assoc,sub_smul]
  · unfold F spread
    rw [integral_smul,integral_sub (d.field_integrable hw (a n) z) (d.field_integrable hw (b n) z)]

end Critical.Shield.Density
