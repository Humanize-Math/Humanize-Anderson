import PaperAlignment.VaryOriginMarks

/-! No undetected gap can occur between a nonzero limit and a bounded
mass offset: crossing a small fixed positive level gives a contradiction. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Set
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u s t : ℝ} {x : ℕ → Frame} {c d : ℕ → ℝ}

theorem step_between {F : ℝ → ℝ} (hf : Continuous F)
    {r v : ℝ} (h₁ : F r ≤ v) (h₂ : v ≤ F 0) :
    ∃ a : ℝ, |a| ≤ |r| ∧ F a = v := by
  rcases le_total r 0 with h|h
  · obtain ⟨a,ha,hh⟩ := intermediate_value_Icc h hf.continuousOn (show v ∈ Icc _ _ from ⟨h₁,h₂⟩)
    exact ⟨a,by rw [abs_of_nonpos ha.2,abs_of_nonpos h]; exact neg_le_neg ha.1,hh⟩
  obtain ⟨a,ha,hh⟩ := intermediate_value_Icc' h hf.continuousOn (show v ∈ Icc _ _ from ⟨h₁,h₂⟩)
  exact ⟨a,by rw [abs_of_nonneg ha.1,abs_of_nonneg h]; exact ha.2,hh⟩

theorem Marks.alive (h : Marks φ W u) (hi : Shape.Inclusion φ W u)
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hc : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u s)))
    {R : ℝ} (hR : 0 < R)
    (hd : ∀ᶠ n in atTop, |(d n-c n) / (x n).i.width| ≤ R) :
    ¬ Tendsto (fun n => score ((x n).law φ W (d n))) atTop (𝓝 0) := by
  intro hz
  let F := score ∘ Shape.laws φ W u
  have hp : Profile F := (family_profile (Shape.family φ W u)).1
  have hs : s ∈ Icc (s-R) (s+R) := ⟨by linarith only [hR],by linarith only [hR]⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn ⟨s,hs⟩ hp.1.continuousOn
  have ht' := hp.2.1 t
  let v := F t/2
  have hv : 0 < v := half_pos ht'
  have hv' : v < F s := (half_lt_self ht').trans_le (hm hs)
  let a (n : ℕ) := (d n - c n) / (x n).i.width
  let g (n : ℕ) (r : ℝ) := c n + (x n).i.width * r
  have hall : ∀ᶠ n in atTop, ∃ r : ℝ, |r| ≤ R ∧ score ((x n).law φ W (g n r)) = v := by
    filter_upwards [hd,hz.eventually (gt_mem_nhds hv),
      ((score_cont.tendsto _).comp hc).eventually (lt_mem_nhds hv')] with n hn h₁ h₂
    have hg : Continuous (g n) := by unfold g; fun_prop
    have h₀ : g n 0 = c n := by simp [g]
    have ha : g n (a n) = d n := by
      unfold g a
      rw [mul_div_cancel₀ _ (x n).i.width_pos.ne']
      ring
    obtain ⟨r,hr,he⟩ := step_between (((x n).continuous_score φ W).comp hg)
      (r := a n) (v := v) (by simp only [Function.comp_apply,ha]; exact h₁.le)
      (by simp only [Function.comp_apply,h₀]; exact h₂.le)
    exact ⟨r,hr.trans hn,he⟩
  let good (n : ℕ) (r : ℝ) := |r| ≤ R ∧ score ((x n).law φ W (g n r)) = v
  classical
  let r (n : ℕ) := if h : ∃ a, good n a then h.choose else (0:ℝ)
  have hr : ∀ᶠ n in atTop, |r n| ≤ R ∧ score ((x n).law φ W (g n (r n))) = v := by
    filter_upwards [hall] with n hn
    change ∃ a, good n a at hn
    change good n (r n)
    simp only [r,dif_pos hn]
    exact hn.choose_spec
  let b := fun n => g n (r n)
  have he : Tendsto (fun n => score ((x n).law φ W (b n))) atTop (𝓝 v) :=
    tendsto_const_nhds.congr' (hr.mono fun _ h => h.2.symm)
  obtain ⟨σ,z,hσ,hz⟩ := canonical_subsequence (x := x) (c := b) hi hw
    (fun h => hv.ne (tendsto_nhds_unique h he))
  have hz' := h (x ∘ σ) (c ∘ σ) (b ∘ σ) s z (hw.along hσ.tendsto_atTop)
    (hc.comp hσ.tendsto_atTop) hz
  have hb : |z-s| ≤ R := by
    apply le_of_tendsto hz'.abs
    filter_upwards [hσ.tendsto_atTop.eventually hr] with n hn
    simp only [Function.comp_apply,b,g,add_sub_cancel_left,mul_div_cancel_left₀ _ (x (σ n)).i.width_pos.ne']
    exact hn.1
  have hu : z ∈ Icc (s-R) (s+R) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hb
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hval : F z = v := tendsto_nhds_unique ((score_cont.tendsto _).comp hz)
    (he.comp hσ.tendsto_atTop)
  exact (not_lt.mpr (hm hu)) (hval.trans_lt (half_lt_self ht'))

end Critical.VaryEndpoint
