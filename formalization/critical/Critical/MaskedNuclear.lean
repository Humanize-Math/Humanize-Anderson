import Critical.NodeMeasurable
import Critical.Nuclear
import Critical.MaskedLevel

/-!
# Nuclear costs for two masks at the same principal operator

The nuclear sublevel sets are closed and separable in operator norm.
Consequently their preimages are measurable even for random bounded
operators known to be measurable only on each input vector. This avoids
any separability assumption on the full algebra of bounded operators.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass Readout MeasureTheory ShortTest TopologicalSpace Finset
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

theorem isClosed_nuclearTail (D : ℝ) :
    IsClosed {J : Operator | NuclearTail J D 0} := by
  apply isClosed_of_closure_subset
  intro J h
  apply NuclearTail.of_approx
  intro ε hε
  obtain ⟨K,hK,hJK⟩ := Metric.mem_closure_iff.mp h ε hε
  rw [dist_eq_norm] at hJK
  exact ⟨K,hJK.le,hK⟩

private abbrev Factors :=
  (ℕ → UnitTorusL2) × (ℕ → UnitTorusL2) × (ℕ → ℝ)

private def terms (n : ℕ) (p : Factors) :=
  ∑ i ∈ range n, p.2.2 i • rank (p.1 i) (p.2.1 i)

private theorem rank_continuous (i : ℕ) :
    Continuous (fun p : Factors => rank (p.1 i) (p.2.1 i)) := by
  have hu : Continuous (fun p : Factors => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hv : Continuous (fun p : Factors => p.2.1 i) :=
    (continuous_apply i).comp continuous_snd.fst
  unfold rank
  exact ((ContinuousLinearMap.smulRightL ℂ UnitTorusL2 UnitTorusL2).continuous.comp
    ((innerSL ℂ).continuous.comp hv)).clm_apply hu

private theorem terms_continuous (n : ℕ) : Continuous (terms n) := by
  unfold terms
  refine continuous_finset_sum _ (fun i _ => ?_)
  have ha : Continuous (fun p : Factors => p.2.2 i) :=
    (continuous_apply i).comp continuous_snd.snd
  exact ha.smul (rank_continuous i)

theorem isSeparable_nuclear : IsSeparable {J : Operator | Nuclear J} := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hs : IsSeparable (⋃ n : ℕ, Set.range (terms n)) :=
    IsSeparable.iUnion fun n => isSeparable_range (terms_continuous n)
  refine hs.closure.mono ?_
  intro J hJ
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨D,h⟩ := hJ
  obtain ⟨n,u,v,a,_,_,he⟩ := h (ε/2) (half_pos hε)
  refine ⟨terms n (u,v,a), Set.mem_iUnion.mpr ⟨n,⟨(u,v,a),rfl⟩⟩,?_⟩
  rw [dist_eq_norm]
  exact he.trans_lt (by linarith only [hε])

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Operator}

private theorem measurable_closed_preimage (h : ∀ u, Measurable (fun ω => T ω u))
    {S : Set Operator} (hc : IsClosed S) (hs : IsSeparable S) :
    MeasurableSet (T ⁻¹' S) := by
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
  exact measurableSet_lt (RandomPrincipal.measurable_norm (fun ω => T ω - J.val)
    (fun u => (h u).sub_const (J.val u))) measurable_const

theorem measurableSet_nuclearTail_of_apply (h : ∀ u, Measurable (fun ω => T ω u)) (D : ℝ) :
    MeasurableSet {ω | NuclearTail (T ω) D 0} :=
  measurable_closed_preimage h (isClosed_nuclearTail D)
    (isSeparable_nuclear.mono fun _ hJ => NuclearTail.nuclear hJ)

theorem measurableSet_nuclear_of_apply (h : ∀ u, Measurable (fun ω => T ω u)) :
    MeasurableSet {ω | Nuclear (T ω)} := by
  have he : {ω | Nuclear (T ω)} = ⋃ n : ℕ, {ω | NuclearTail (T ω) n 0} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · rintro ⟨D,hD⟩
      obtain ⟨n,hn⟩ := exists_nat_ge D
      exact ⟨n,hD.mono hn le_rfl⟩
    · rintro ⟨n,hn⟩
      exact hn.nuclear
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_nuclearTail_of_apply h n

theorem measurableSet_nuclear : MeasurableSet {J : Operator | Nuclear J} :=
  measurableSet_nuclear_of_apply (T := id)
    (fun u => (ContinuousLinearMap.apply ℂ UnitTorusL2 u).measurable)

/-- This theorem also covers the convention sInf ∅ = 0 away from the
nuclear operators. No finite-cost assumption on the samples is needed. -/
theorem measurable_nuc_of_apply (h : ∀ u, Measurable (fun ω => T ω u)) :
    Measurable (fun ω => nuc (T ω)) := by
  apply measurable_of_Iic
  intro D
  have he : (fun ω => nuc (T ω)) ⁻¹' Set.Iic D =
      {ω | NuclearTail (T ω) D 0} ∪ ({ω | Nuclear (T ω)}ᶜ ∩ {ω | (0:ℝ) ≤ D}) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_union,Set.mem_inter_iff,
      Set.mem_compl_iff,Set.mem_setOf_eq]
    by_cases hn : Nuclear (T ω)
    · exact ⟨fun hle => Or.inl (hn.tail.mono hle le_rfl),
        fun h' => h'.elim NuclearTail.nuc_le (fun hc => (hc.1 hn).elim)⟩
    · have h₀ : {d | NuclearTail (T ω) d 0} = ∅ := by
        ext d
        change NuclearTail (T ω) d 0 ↔ False
        exact iff_false_intro fun hd => hn hd.nuclear
      rw [nuc,h₀,Real.sInf_empty]
      exact ⟨fun hle => Or.inr ⟨hn,hle⟩,
        fun h' => h'.elim (fun hd => (hn hd.nuclear).elim) (fun hc => hc.2)⟩
  rw [he]
  exact (measurableSet_nuclearTail_of_apply h D).union
    ((measurableSet_nuclear_of_apply h).compl.inter (measurableSet_le measurable_const measurable_const))

theorem measurable_nuc : Measurable nuc :=
  measurable_nuc_of_apply (T := id)
    (fun u => (ContinuousLinearMap.apply ℂ UnitTorusL2 u).measurable)

theorem measurable_of_nuclear_apply (h : ∀ u, Measurable (fun ω => T ω u))
    (hn : ∀ ω, Nuclear (T ω)) : Measurable T := by
  apply measurable_of_isClosed
  intro S hs
  have he : T ⁻¹' S = T ⁻¹' (S ∩ closure {J : Operator | Nuclear J}) := by
    ext ω
    exact ⟨fun hω => ⟨hω,subset_closure (hn ω)⟩,fun hω => hω.1⟩
  rw [he]
  exact measurable_closed_preimage h (hs.inter isClosed_closure)
    (isSeparable_nuclear.closure.mono Set.inter_subset_right)

namespace Modes.Sample
variable (d e : Sample Ω)

/-- Damping by i controls the inverse without a spectral gap on the real axis. -/
theorem damped_norm (ω : Ω) : ‖d.damped ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  let u : UnitTorusDomain := ⟨d.damped ω f,(d.damped_spec ω).inDomain f⟩
  have he : d.A ω u - Complex.I • (u:UnitTorusL2) = f := (d.damped_spec ω).apply_inverse f
  have hr : (⟪(u:UnitTorusL2),d.A ω u⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.1 ((inner_conj_symm (𝕜 := ℂ) (d.A ω u) (u:UnitTorusL2)).trans
      (d.symmetric ω u u))
  have hm : -(⟪(u:UnitTorusL2),f⟫_ℂ).im = ‖(u:UnitTorusL2)‖^2 := by
    rw [← he,inner_sub_right,inner_smul_right,
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u:UnitTorusL2)).trans (Complex.ofReal_pow _ _).symm]
    simp [Complex.sub_im,hr,← Complex.ofReal_pow]
  have hb := ((neg_le_abs _).trans (Complex.abs_im_le_norm _)).trans
    (norm_inner_le_norm (𝕜 := ℂ) (u:UnitTorusL2) f)
  rw [hm, sq] at hb
  change ‖(u:UnitTorusL2)‖ ≤ 1 * ‖f‖
  rw [one_mul]
  by_cases hu : (u:UnitTorusL2) = 0
  · rw [hu,norm_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hu)

theorem damped_sub (h : d.ref.D = e.ref.D) (ω : Ω) :
    d.damped ω - e.damped ω = d.damped ω * (e.V ω - d.V ω) * e.damped ω := by
  refine inverse_step (d.damped_spec ω) (e.damped_spec ω) ?_
  intro u
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, d.apply,e.apply,h,
    ContinuousLinearMap.sub_apply]
  abel

theorem damped_nuclear (h : d.ref.D = e.ref.D) (ω : Ω) (hv : Nuclear (d.V ω - e.V ω)) :
    Nuclear (d.damped ω - e.damped ω) ∧ nuc (d.damped ω - e.damped ω) ≤ nuc (d.V ω - e.V ω) := by
  have hs : Nuclear (e.V ω - d.V ω) := by simpa only [neg_sub] using hv.neg
  rw [d.damped_sub e h ω]
  refine ⟨hs.sandwich _ _,(nuc_sandwich_le hs _ _).trans ?_⟩
  rw [nuc_sub_comm (e.V ω)]
  refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hv.nonneg) (e.damped_norm ω)).trans ?_
  exact mul_le_of_le_one_left hv.nonneg (d.damped_norm ω)

theorem damped_sub_apply_measurable (u : UnitTorusL2) :
    Measurable (fun ω => (d.damped ω - e.damped ω) u) := by
  letI : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  exact (d.damped_measurable.apply_continuousLinearMap u).sub
    (e.damped_measurable.apply_continuousLinearMap u)

theorem damped_sub_measurable (h : d.ref.D = e.ref.D) (hv : ∀ ω, Nuclear (d.V ω - e.V ω)) :
    Measurable (fun ω => d.damped ω - e.damped ω) :=
  measurable_of_nuclear_apply (d.damped_sub_apply_measurable e)
    (fun ω => (d.damped_nuclear e h ω (hv ω)).1)

theorem damped_cost_measurable : Measurable (fun ω => nuc (d.damped ω - e.damped ω)) :=
  measurable_nuc_of_apply (d.damped_sub_apply_measurable e)

theorem damped_cost_integrable {μ : Measure Ω} {B : Ω → ℝ} (h : d.ref.D = e.ref.D)
    (hv : ∀ ω, Nuclear (d.V ω - e.V ω)) (hi : Integrable B μ)
    (hb : ∀ ω, nuc (d.V ω - e.V ω) ≤ B ω) :
    Integrable (fun ω => nuc (d.damped ω - e.damped ω)) μ := by
  apply hi.mono' (d.damped_cost_measurable e).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    obtain ⟨hn,hle⟩ := d.damped_nuclear e h ω (hv ω)
    rw [Real.norm_of_nonneg hn.nonneg]
    exact hle.trans (hb ω)

end Modes.Sample
end Critical
