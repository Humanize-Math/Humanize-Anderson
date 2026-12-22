import PaperAlignment.VaryEndpointSurvive
import PaperAlignment.VaryEndpointComplete
import PaperAlignment.VaryEndpointDetect
import PaperAlignment.VaryEndpointLocate

/-! Partial endpoint theorem for the true anisotropic physical operators.
The selected mass intervals are allowed to depend on the sequence. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory.Chart Shooting
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  [StandardBorelSpace Ω] [Nonempty Ω]
  {x : ℕ → Frame} {u : ℝ}

theorem physical_bands
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    (∃ (I : ℕ → Interval) (δ : ℝ), 0 < δ ∧ (∀ n, (I n).1 < (I n).2) ∧
      IsCompact (closure (⋃ n, (x n).law φ W '' points (I n))) ∧
      (∀ {σ : ℕ → ℕ} {c : ℕ → ℝ} {ν : Law},
        Tendsto σ atTop atTop → (∀ᶠ n in atTop, c n ∈ points (I (σ n))) →
        Tendsto (fun n => (x (σ n)).law φ W (c n)) atTop (𝓝 ν) → NonGaussian testLaw ν) ∧
      ∀ᶠ n in atTop, |(x n).referenceMass φ W - 1| ≤ (x n).outerRadius φ ∧
        ∀ z ∈ points (I n), |z-1| < (x n).outerRadius φ ∧ δ ≤ score ((x n).law φ W z)) ∧
    ∀ c : ℕ → ℝ, (∀ᶠ n in atTop, (x n).outerRadius φ ≤ |c n - 1|) →
      Tendsto (fun n => score ((x n).law φ W (c n))) atTop (𝓝 0) ∧
        ∀ t : ℝ, 0 < t → Tendsto (fun n => (P : Measure Ω).real
          {ω | t ≤ ‖to94 (kernel16 ((x n).value φ W (c n) ω))‖}) atTop (𝓝 0) := by
  constructor
  · obtain ⟨ρ,hρ,hh⟩ := matrix_motion_complete φ W hw
    have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
    obtain ⟨β,⟨α,d,rfl,hp,hs,hr,h⟩,hu⟩ := (hh.and_eventually he).exists
    have ha := hρ.trans_le hs
    obtain ⟨s,m,B,J,A,D,k,I,cert,ho,hv⟩ := h.certificates hw ha hr hu hp
      FixedMass.talenti_sharp_sobolev_four
    have hc := cert.detected hw ha ho hv
    obtain ⟨δ,hd,hl⟩ := hc.lower
    refine ⟨I,δ,hd,ho,hc.compact,hc.cluster,?_⟩
    filter_upwards [hl,hw.length.eventually (Frame.localize φ W hd)] with n hn hn'
    have hloc := hn' (x n) le_rfl
    exact ⟨(hloc _ (hn _ ⟨le_rfl,(ho n).le⟩)).2,fun z hz =>
      ⟨(hloc z (hn z hz)).1,hn z hz⟩⟩
  · intro c hc
    exact ⟨Frame.exterior_escape φ W hw.length hc,
      fun t ht => Frame.exterior_probability φ W hw.length hc ht⟩

end Critical.VaryEndpoint
