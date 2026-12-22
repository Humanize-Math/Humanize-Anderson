import PaperAlignment.SingleShadow

/-! Part II, §19. Transfer the centered readout rate along the same realized
chart as in the identification of the deterministic calibration difference. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]
    {e : X ≃ₜ Law} {S : Scheme Cutoff K X} {c : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ} {U : Type*} [MeasurableSpace U] {Q : ProbabilityMeasure U}

theorem window_representation [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]
    (h : LocalEstimates φ W e S u Q) {ν : ℝ → Law} (hw : WindowLimit φ W u ν)
    (m : ℝ) : ∃ p, S.Represents p (e.symm (ν m)) := by
  have hphys := physical_estimates φ W e S h
  have ha := hphys.finite.approximation
  have hd := PhysicalEstimates.detection φ W e S hphys
  obtain ⟨i,hi⟩ := Cutoff.exists_sequence u
  rw [← h.cutoff] at hi
  obtain ⟨σ,p,ρ,_,hf⟩ := S.subfamily ha (S.rigidity ha hphys.finite.comparison) hi
  let b := center ((score ∘ e) ∘ ρ)
  have eq (m : ℝ) : ν m = e (ρ (m+b)) := by
    let j := i ∘ σ
    let z := fun n => (j n, referenceMass φ W (j n) + (j n).width * m)
    have hz : Tendsto z atTop (window φ W u (𝓝 m)) := by
      refine (window_spec φ W).mpr ⟨h.cutoff ▸ hf.terminal,?_⟩
      have heq (n) : displacement φ W (z n).1 (z n).2 = m := by
        change displacement φ W (j n) (referenceMass φ W (j n) + (j n).width * m) = m
        rw [displacement, ← Cutoff.normalized, add_sub_cancel_left,
          mul_div_cancel_left₀ _ (j n).width_pos.ne']
      simp_rw [heq]
      exact tendsto_const_nhds
    have hc' := S.centered_limit _ hd hf (m := m) (c := fun n => (z n).2)
      (by simp_rw [location_exact φ W e S hphys]; exact ((window_spec φ W).mp hz).2)
    apply tendsto_nhds_unique ((hw.weak m).comp hz)
    simpa only [Function.comp_def,h.law,actual,Scheme.recenter,b,j,z] using
      (e.continuous.tendsto _).comp hc'
  obtain ⟨r,hr,_⟩ := hf.realizes (m+b)
  rw [eq m,Homeomorph.symm_apply_apply]
  exact ⟨r,hr⟩

theorem window_deviation [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]
    (h : LocalEstimates φ W e S u Q) {ν : ℝ → Law} (hw : WindowLimit φ W u ν)
    (J : ℕ → Fourier → ℝ) (ho : ∀ᶠ j in atTop, h.observable.J j = J j)
    (ht : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∃ D : ℝ, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        deviation (e (S.coarse j (S.data (i n) (a n) j))) (J j) ≤
          D * scale j ^ (-(1/4:ℝ)))
    (m : ℝ) : ∃ D : ℝ, ∀ᶠ j in atTop,
      deviation (ν m) (J j) ≤ D * scale j ^ (-(1/4:ℝ)) := by
  obtain ⟨p,⟨i,a,x,hi,hx,hl⟩,hp⟩ := window_representation h hw m
  have ha := (physical_estimates φ W e S h).finite.approximation
  obtain ⟨C,hC,herr⟩ := h.error
  obtain ⟨D,hD⟩ := ht i a x (h.cutoff ▸ hi) hx
  refine ⟨D+3*C,?_⟩
  have hc := h.positive
  filter_upwards [hD,ho,hp,herr,exp_le_quarter (half_pos hc)] with j hd he hr h₁ h₂
  rw [← he] at hd ⊢
  let M := Real.exp (h.rate * scale j / 2)
  have hM : 1 ≤ M := Real.one_le_exp_iff.mpr (by have := scale_pos j; positivity)
  have hw' := ((e.continuous.comp (ha.coarse_cont j)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp hl j))
  have hs := limit_deviation h.metric hM (h.observable.continuous j)
    (h.observable.bound j) (h.observable.lip j) (e.symm (ν m)) (S.coarse j (p j))
    hw' hd
  rw [Homeomorph.apply_symm_apply] at hs
  rw [add_mul]
  refine hs.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (hr.trans h₁) (by linarith)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 3*C by positivity))
  rw [show -(h.rate/2)*scale j = h.rate*scale j/2 + -h.rate*scale j by ring,Real.exp_add]
  unfold M
  ring

end Critical.Single
