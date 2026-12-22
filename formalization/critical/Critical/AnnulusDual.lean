import Critical.AnnulusBasis

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularDualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}






open TopologicalSpace

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [SeparableSpace H] [SecondCountableTopology (H →L[ℝ] ℝ)]

omit [SecondCountableTopology (H →L[ℝ] ℝ)] in
private theorem dual_norm (V : Ω → (H →L[ℝ] ℝ)) (hV : ∀ u, Measurable (fun ω => V ω u)) :
    Measurable (fun ω => ‖V ω‖) := by
  let d := denseSeq H
  apply measurable_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · have he : (fun ω => ‖V ω‖) ⁻¹' Set.Iic r =
        ⋂ j, {ω | ‖V ω (d j)‖ ≤ r * ‖d j‖} := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_iInter,Set.mem_setOf_eq]
      constructor
      · intro h j
        exact ((V ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      · intro h
        apply ContinuousLinearMap.opNorm_le_bound _ hr
        intro u
        exact (denseRange_denseSeq H).induction_on
          (p := fun v => ‖V ω v‖ ≤ r * ‖v‖) u
          (isClosed_le (V ω).continuous.norm (continuous_const.mul continuous_norm)) h
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_le (hV (d j)).norm measurable_const
  · have he : (fun ω => ‖V ω‖) ⁻¹' Set.Iic r = ∅ := by
      ext ω
      change ‖V ω‖ ≤ r ↔ False
      exact iff_false_intro fun h => hr ((norm_nonneg _).trans h)
    rw [he]
    exact MeasurableSet.empty


theorem dual_measured {T : Ω → H →L[ℝ] ℝ}
    (h : ∀ u, Measurable (fun ω => T ω u)) : StronglyMeasurable T := by
  apply Measurable.stronglyMeasurable
  apply measurable_of_isClosed
  intro S hc
  have hs : TopologicalSpace.IsSeparable S := by
    simpa using isSeparable_range (continuous_subtype_val (p:=fun x => x ∈ S))
  obtain ⟨U,hU,hcount,hd⟩ := hs.exists_countable_dense_subset
  letI : Countable U := hcount.to_subtype
  have he : T ⁻¹' S =
      ⋂ n : ℕ, ⋃ J : U, {ω | ‖T ω - J.val‖ < 1 / ((n:ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iInter,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro hω n
      obtain ⟨J,hJ,hj⟩ := Metric.mem_closure_iff.mp (hd hω)
        (1 / ((n:ℝ) + 1)) (by positivity)
      rw [dist_eq_norm] at hj
      exact ⟨⟨J,hJ⟩,hj⟩
    · intro hh
      apply hc.closure_subset_iff.mpr hU
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨J,hj⟩ := hh n
      exact ⟨J,J.property,by rw [dist_eq_norm]; exact hj.trans hn⟩
  rw [he]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro J
  exact measurableSet_lt (dual_norm (fun ω => T ω - J.val)
    (fun u => (h u).sub_const (J.val u))) measurable_const


theorem functional_measured {T : Ω → H →L[ℝ] ℂ}
    (h : ∀ u, Measurable (fun ω => T ω u)) : StronglyMeasurable T := by
  let c : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let f (x : (H →L[ℝ] ℝ) × (H →L[ℝ] ℝ)) := c.comp x.1 + (Complex.I • c).comp x.2
  have hf : Continuous f :=
    (continuous_fst.const_clm_comp c).add (continuous_snd.const_clm_comp _)
  let a := fun ω => Complex.reCLM.comp (T ω)
  let b := fun ω => Complex.imCLM.comp (T ω)
  have he : T = f ∘ (fun ω => (a ω,b ω)) := by
    funext ω
    ext x : 1
    change T ω x = (((T ω x).re:ℝ):ℂ) + Complex.I * ((T ω x).im:ℂ)
    rw [mul_comm,Complex.re_add_im]
  rw [he]
  exact hf.comp_stronglyMeasurable
    ((dual_measured (T:=a) (fun u => Complex.reCLM.measurable.comp (h u))).prodMk
      (dual_measured (T:=b) (fun u => Complex.imCLM.measurable.comp (h u))))

end Critical.Shield.Method.Vary.Lens.Annular
