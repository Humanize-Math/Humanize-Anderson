import Critical.StayInterior

/-! No profile enters the small-coupling thresholds of the residual
test. Keep the profile inside each of the four successive quantifiers. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace
local instance instShapeExitInterior : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}

theorem uniform_trial_interior
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ (φ : UnitTorusMollifier) R, Nonempty (Trial φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [stays_budget hk hd, stay_loss f (contactBound_pos hd).le,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g hb hl hg hu
  change 0 < g at hg
  rintro φ R ⟨v⟩
  obtain ⟨hn,hs,hb',ha⟩ := hb v.N v.length
  have hs' := v.short.trans hs
  obtain ⟨ht,hl',hy⟩ := hl v.y.S v.y.positive hs'
  refine ⟨v.y.d,⟨v.y.S,v.y.positive,hs',v.J,v.high,
    fun k => (v.waves k).wave hg v.y.positive,?_⟩⟩
  have h₀ := v.stop.comparison hk hn (v.coupling.trans_le hu.le)
  rw [v.coupling] at h₀
  have h₁ := v.y.transfer (Real.rpow_pos_of_pos hg (5/4:ℝ)) (pow_pos hg 5).le hy ht Q hf
  rw [v.real_score]
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₀.trans (add_le_add ha hb'))
    (h₁.trans hl')).trans ?_)
  rw [← add_one_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right v.price (by positivity)

theorem uniform_prefix_interior
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ (φ : UnitTorusMollifier) R, Nonempty (PrefixData φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [uniform_trial_interior W f hf K δ hk hd,lowBox_small hd,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g ht hl hg hu
  change 0 < g at hg
  rintro φ R ⟨v⟩
  apply ht φ R
  refine ⟨v.N,v.L,v.p,v.coupling,v.unmasked,v.y,v.stop,v.short,v.price,lowBox g,
    lowBox_high hg,?_⟩
  intro k
  exact (v.waves k k.property).physical hg hu.le v.y.positive hk v.shifts.covariant v.mean
    (hl v.length v.y.positive v.short v.cube k k.property)

theorem uniform_evidence_interior
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ (φ : UnitTorusMollifier) R, Nonempty (Evidence φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [uniform_prefix_interior W f hf K δ hk hd,stays_budget hk hd,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g hs ht hg hu
  change 0 < g at hg
  rintro φ R ⟨v⟩
  have hn : (g^2)⁻¹ ≤ v.N := by
    have he : v.p.i.y = 2*Real.pi^2 * (v.p.g⁻¹)^2 := v.p.i.reciprocal
    have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
    have hv := le_mul_of_one_le_left (sq_nonneg v.p.g⁻¹) hp
    conv_lhs => rw [← v.coupling,← inv_pow]
    linarith only [v.p.size.upper,hv,he]
  have hr := v.short.trans (ht v.N hn).2.1
  let a := v.y.source Q v.G v.cube v.principal
  have hb (x : Ω) : ‖a.W x‖ ≤ v.y.limitNorm + ‖a.M‖ :=
    (norm_sub_le _ _).trans (add_le_add (v.y.bounded x) le_rfl)
  have hc := v.shifts.covariant
  exact hs φ R ⟨v.N,v.L,v.p,v.coupling,v.unmasked,v.y,v.stop,v.shifts,v.short,v.price,
    v.G,v.cube,v.principal,(v.moments.smooth.bounds hc hg hu.le v.y.positive hr hk).1,
    v.moments.checked hg hu.le v.y.positive hr hk hc hb⟩

theorem uniform_kernels_interior
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ (φ : UnitTorusMollifier) R, Nonempty (KernelEvidence φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [uniform_evidence_interior W f hf K δ hk hd,stays_budget hk hd,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g hs ht hg hu
  change 0 < g at hg
  rintro φ R ⟨v⟩
  have hn : (g^2)⁻¹ ≤ v.N := by
    have he : v.p.i.y = 2*Real.pi^2 * (v.p.g⁻¹)^2 := v.p.i.reciprocal
    have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
    have hv := le_mul_of_one_le_left (sq_nonneg v.p.g⁻¹) hp
    conv_lhs => rw [← v.coupling,← inv_pow]
    linarith only [v.p.size.upper,hv,he]
  have hr := v.short.trans (ht v.N hn).2.1
  have ht' : v.y.S ≤ 1/2 := hr.trans ((pow_le_pow_left₀ hg.le hu.le 4).trans (by norm_num))
  exact hs φ R ⟨v.N,v.L,v.p,v.coupling,v.unmasked,v.y,v.stop,v.shifts,v.short,v.price,
    v.G,v.cube,v.principal,v.kernels.moments v.y.positive ht' hg⟩

end Critical.Trajectory.FirstContact
end
