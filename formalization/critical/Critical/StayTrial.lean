import Critical.StayPath
import Critical.StayPhysical
import Critical.StayLoss

/-! The two scalar comparisons and the two physical correctors are
assembled on the same prefix. The probability space is unchanged. -/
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

structure Trial where
  N : ℝ
  L : ℝ
  p : Record.Point N L
  coupling : p.g = g
  unmasked : R =ᵐ[(Q : Measure Ω)] RecordContour.original p φ W
  y : Contact Ω δ
  stop : Stopped p φ W y f K
  short : y.S ≤ Real.exp (-2*δ*N)
  price : 2*Real.exp (1/2)+1+auxCost f (contactBound δ) ≤ K
  J : Finset (Grid 4)
  high : ∀ k ∉ J, g⁻¹ ≤ 1 + frequency k
  waves : ∀ k : J, Physical Q y.d y.S g K k

variable {φ W f R g K δ}

theorem Trial.length (v : Trial φ W f R g K δ) : (g^2)⁻¹ ≤ v.N := by
  have he : v.p.i.y = 2*Real.pi^2 * (v.p.g⁻¹)^2 := v.p.i.reciprocal
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hv := le_mul_of_one_le_left (sq_nonneg v.p.g⁻¹) hp
  conv_lhs => rw [← v.coupling,← inv_pow]
  linarith only [v.p.size.upper,hv,he]

theorem Trial.real_score (v : Trial φ W f R g K δ) :
    M Q (realEntry R f) = M Q (realEntry (RecordContour.original v.p φ W) f) := by
  apply integral_congr_ae
  filter_upwards [v.unmasked] with x hx
  simp only [realEntry,hx]

theorem trial_interior (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (Trial φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [stays_budget hk hd, stay_loss f (contactBound_pos hd).le,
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
  have h₁ := v.y.transfer (Real.rpow_pos_of_pos hg (5/4:ℝ)) (pow_pos hg 5).le hy ht Q hf
  rw [v.real_score]
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₀.trans (add_le_add ha hb'))
    (h₁.trans hl')).trans ?_)
  rw [← add_one_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right v.price (by positivity)

end Critical.Trajectory.FirstContact
