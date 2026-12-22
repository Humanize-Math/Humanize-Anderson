import PaperAlignment.StayExterior

/-! Carry the smaller Fourier budget through the physical first-contact
estimates. The multiscale sources and their moment bounds are reused. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (f : UnitTorusL2) (R : Ω → UnitTorusOperator) (g K δ : ℝ)

structure Trial_three where
  N : ℝ
  L : ℝ
  p : Record.Point N L
  coupling : p.g = g
  unmasked : R =ᵐ[(Q : Measure Ω)] RecordContour.original p φ W
  y : Contact Ω δ
  stop : Stopped p φ W y f K
  short : y.S ≤ Real.exp (-2*δ*N)
  price : 2*Real.exp (1/2)+1+auxCost_three f (contactBound δ) ≤ K
  J : Finset (Grid 4)
  high : ∀ k ∉ J, g⁻¹ ≤ 1 + frequency k
  waves : ∀ k : J, Physical Q y.d y.S g K k

variable {φ W f R g K δ}

theorem Trial_three.length (v : Trial_three φ W f R g K δ) : (g^2)⁻¹ ≤ v.N := by
  have he : v.p.i.y = 2*Real.pi^2 * (v.p.g⁻¹)^2 := v.p.i.reciprocal
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hv := le_mul_of_one_le_left (sq_nonneg v.p.g⁻¹) hp
  conv_lhs => rw [← v.coupling,← inv_pow]
  linarith only [v.p.size.upper,hv,he]

theorem Trial_three.real_score (v : Trial_three φ W f R g K δ) :
    M Q (realEntry R f) = M Q (realEntry (RecordContour.original v.p φ W) f) := by
  apply integral_congr_ae
  filter_upwards [v.unmasked] with x hx
  simp only [realEntry,hx]

theorem trial_interior_three (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : StayProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (Trial_three φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [stays_budget hk hd, stay_loss_three f (contactBound_pos hd).le,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g hb hl hg hu
  change 0 < g at hg
  rintro R ⟨v⟩
  obtain ⟨hn,hs,hb',ha⟩ := hb v.N v.length
  have hs' := v.short.trans hs
  obtain ⟨ht,hl',hy⟩ := hl v.y.S v.y.positive hs'
  refine ⟨v.y.d,⟨v.y.S,v.y.positive,hs',v.J,v.high,
    fun k => (v.waves k).wave hg v.y.positive,?_⟩⟩
  have h₀ := v.stop.comparison hk hn (v.coupling.trans_le hu.le)
  rw [v.coupling] at h₀
  have h₁ := v.y.transfer_three (Real.rpow_pos_of_pos hg (5/4:ℝ)) (pow_pos hg 5).le hy ht Q hf
  rw [v.real_score]
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₀.trans (add_le_add ha hb'))
    (h₁.trans hl')).trans ?_)
  rw [← add_one_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right v.price (by positivity)

end Critical.Trajectory.FirstContact

namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}

section
variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (f : UnitTorusL2) (R : Ω → UnitTorusOperator) (g K δ : ℝ)

structure PrefixData_three where
  N : ℝ
  L : ℝ
  p : Record.Point N L
  coupling : p.g = g
  unmasked : R =ᵐ[(Q : Measure Ω)] RecordContour.original p φ W
  y : Contact Ω δ
  stop : Stopped p φ W y f K
  shifts : stop.Shifts
  short : y.S ≤ Real.exp (-2*δ*N)
  price : 2*Real.exp (1/2)+1+auxCost_three f (contactBound δ) ≤ K
  G : KineticMatrix
  cube : matrixCube G (1/8)
  principal : y.a.D = (matrixHeat G cube).D
  mean : ‖(y.source Q G cube principal).M‖ ≤ K/4*g^(29/16:ℝ)
  waves : ∀ k ∈ lowBox g, CheckedColumn (y.source Q G cube principal) g K k

variable {φ W f R g K δ}

theorem PrefixData_three.length (v : PrefixData_three φ W f R g K δ) : (g^2)⁻¹ ≤ v.N := by
  have he : v.p.i.y = 2*Real.pi^2 * (v.p.g⁻¹)^2 := v.p.i.reciprocal
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hv := le_mul_of_one_le_left (sq_nonneg v.p.g⁻¹) hp
  conv_lhs => rw [← v.coupling,← inv_pow]
  linarith only [v.p.size.upper,hv,he]

theorem prefix_interior_three (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : StayProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (PrefixData_three φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [trial_interior_three φ W f hf K δ hk hd,lowBox_small hd,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g ht hl hg hu
  change 0 < g at hg
  rintro R ⟨v⟩
  apply ht R
  refine ⟨v.N,v.L,v.p,v.coupling,v.unmasked,v.y,v.stop,v.short,v.price,lowBox g,
    lowBox_high hg,?_⟩
  intro k
  exact (v.waves k k.property).physical hg hu.le v.y.positive hk v.shifts.covariant v.mean
    (hl v.length v.y.positive v.short v.cube k k.property)

end
section
variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (f : UnitTorusL2) (R : Ω → UnitTorusOperator) (g K δ : ℝ)

structure Evidence_three where
  N : ℝ
  L : ℝ
  p : Record.Point N L
  coupling : p.g = g
  unmasked : R =ᵐ[(Q : Measure Ω)] RecordContour.original p φ W
  y : Contact Ω δ
  stop : Stopped p φ W y f K
  shifts : stop.Shifts
  short : y.S ≤ Real.exp (-2*δ*N)
  price : 2*Real.exp (1/2)+1+auxCost_three f (contactBound δ) ≤ K
  G : KineticMatrix
  cube : matrixCube G (1/8)
  principal : y.a.D = (matrixHeat G cube).D
  moments : Moments (y.source Q G cube principal) g K

variable {φ W f R g K δ}

theorem evidence_interior_three (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : StayProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (Evidence_three φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [prefix_interior_three φ W f hf K δ hk hd,stays_budget hk hd,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g hs ht hg hu
  change 0 < g at hg
  rintro R ⟨v⟩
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
  exact hs R ⟨v.N,v.L,v.p,v.coupling,v.unmasked,v.y,v.stop,v.shifts,v.short,v.price,
    v.G,v.cube,v.principal,(v.moments.smooth.bounds hc hg hu.le v.y.positive hr hk).1,
    v.moments.checked hg hu.le v.y.positive hr hk hc hb⟩

end

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (f : UnitTorusL2) (R : Ω → UnitTorusOperator) (g K δ : ℝ)

structure KernelEvidence_three where
  N : ℝ
  L : ℝ
  p : Record.Point N L
  coupling : p.g = g
  unmasked : R =ᵐ[(Q : Measure Ω)] RecordContour.original p φ W
  y : Contact Ω δ
  stop : Stopped p φ W y f K
  shifts : stop.Shifts
  short : y.S ≤ Real.exp (-2*δ*N)
  price : 2*Real.exp (1/2)+1+auxCost_three f (contactBound δ) ≤ K
  G : KineticMatrix
  cube : matrixCube G (1/8)
  principal : y.a.D = (matrixHeat G cube).D
  kernels : InteriorKernels (y.source Q G cube principal) g K

variable {φ W f R g K δ}

theorem kernels_interior_three (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : StayProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (KernelEvidence_three φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [evidence_interior_three φ W f hf K δ hk hd,stays_budget hk hd,
    self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with g hs ht hg hu
  change 0 < g at hg
  rintro R ⟨v⟩
  have hn : (g^2)⁻¹ ≤ v.N := by
    have he : v.p.i.y = 2*Real.pi^2 * (v.p.g⁻¹)^2 := v.p.i.reciprocal
    have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
    have hv := le_mul_of_one_le_left (sq_nonneg v.p.g⁻¹) hp
    conv_lhs => rw [← v.coupling,← inv_pow]
    linarith only [v.p.size.upper,hv,he]
  have hr := v.short.trans (ht v.N hn).2.1
  have ht' : v.y.S ≤ 1/2 := hr.trans ((pow_le_pow_left₀ hg.le hu.le 4).trans (by norm_num))
  exact hs R ⟨v.N,v.L,v.p,v.coupling,v.unmasked,v.y,v.stop,v.shifts,v.short,v.price,
    v.G,v.cube,v.principal,v.kernels.moments v.y.positive ht' hg⟩

end Critical.Trajectory.FirstContact
