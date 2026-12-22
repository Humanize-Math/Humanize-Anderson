import Critical.PathRuns

/-! The two probe widths can be treated together before any paths
have been selected. A single chart then suffices for the limiting law. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α L ρ B : ℝ} (d : LocalPlan (α/2)) (hL : 0 < L)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


variable {φ W u d hL} [StandardBorelSpace Ω] [Nonempty Ω]

theorem MotionInputs.observations (h : MotionInputs φ W u d hL)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ α)
    (hr : 0 < ρ) (hs' : 20*α ≤ 1) (hu : d.s.β ≤ 1/100000000) :
    ∃ (q : Chart) (p : q.FixedObservations φ W u ρ), p.d.s.β = d.s.β := by
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨B,⟨s,m,hd,hδ,⟨g⟩,hh,h₀,ha,hclip,ht⟩,hB,hc,hv⟩ := (h.and_eventually
    ((fixed_range φ W d hL.le hp).and
      ((Alarm.OffBall.clipping W φ hH).and (calibrate W φ u hu hT)))).exists
  have hb := hB.positive
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,⟨hx,hz,hl⟩,h₁,h₂,h₃⟩ := (ht.and_eventually
    ((uniform_tail W φ m 2 (by norm_num) g hb hT).and
      ((uniform_tail W φ m L (by linarith) g hb hT).and (hv s m hd hδ g hh)))).exists
  obtain ⟨a,hta,hm₁⟩ := h₁ _ hx
  obtain ⟨z,htz,hm₂⟩ := h₂ _ hz
  obtain ⟨R,hR,b,hb₁,hb₂,hb₃,hb₄,hJ⟩ := (hl.and_eventually h₃).exists
  obtain ⟨J,⟨hp',hh'⟩,hs₀⟩ := ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually hJ).exists
  obtain ⟨hA,_,⟨f,hf⟩,hcontrol⟩ := hs₀ hp'
  obtain ⟨k,⟨q,mesh,align,hw⟩,ht,hk₀⟩ := ((hh' f hf).and_eventually hcontrol).exists
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip]) i.length_pos.le))⟩
  exact ⟨(q.dimensions α hL).guarded,hw.resolve hT hp hs hB h₀ hd hK hk'
    hta htz (hm₁ K hm) (hm₂ K hm) hL (hr.trans_le hs) hs' hh ha hh₀ hf hA
    (by linarith only [hu]) ht hk₀⟩

theorem MotionFamily.observations (h : MotionFamily φ W u) (hT : TalentiSharpSobolev4) :
    FixedObservationFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨α,L,hL,d,rfl,hp,hs,hr,h⟩,hu⟩
  exact h.observations hT hp hs hρ hr hu

end Critical.Trajectory.Chart
