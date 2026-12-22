import Critical.StayTranslate
import Critical.StayMean
import Critical.StayZ
import Critical.StayVariance
import Critical.StayProduct
import Critical.StayBox
import Critical.StayTrial

/-! First contact in terms of the two Fourier variance envelopes.
All waves use the same gap and actual averaged potential. The sign
of the scalar mass at contact is unrestricted. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g K : ℝ} {a : Source Q d S} {k : Grid 4}

theorem mean_le (a : Source Q d S) (k : Grid 4) : |a.μ k| ≤ ‖a.M‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] using
    a.M.le_opNorm (torusOperatorMode 1 k)

structure CheckedColumn (a : Source Q d S) (g K : ℝ) (k : Grid 4) where
  estimate : a.Estimates g K k
  split : a.Split g K k
  contact : 3*g^2 + |a.z g k| ≤ |a.μ k|

namespace CheckedColumn
variable (h : CheckedColumn a g K k) (hg : 0 < g) (hu : g ≤ 1) (hs : 0 < S)

include hg hu hs h in
theorem subtracted : |a.z g k| ≤ h.estimate.C*greenCost h.estimate.c*g^2 := by
  obtain ⟨hp,he⟩ := a.z_bound hg hs k h.estimate.hw (h.estimate.single hg hu hs)
  rwa [abs_of_nonneg hp]

include h hg hu hs in
theorem total (hm : ‖a.M‖ ≤ K/4*g^(29/16:ℝ)) (hl : |S*matrixSymbol a.G k| ≤ g^2) :
    ‖a.M‖ + |a.shift g k| ≤ K*g^(29/16:ℝ) := by
  have hc := greenCost_nonneg h.estimate.hc
  have ha := h.estimate.hC
  have hd : g^2 ≤ g^(29/16:ℝ) := by
    rw [← Real.rpow_natCast g 2]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  have he := mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ h.estimate.C*greenCost h.estimate.c+1)
  have hh := mul_le_mul_of_nonneg_right h.estimate.allowance
    (Real.rpow_pos_of_pos hg (29/16:ℝ)).le
  have hk : 0 ≤ K := le_trans (by positivity) h.estimate.allowance
  rw [Source.shift]
  refine (add_le_add le_rfl ((abs_sub _ _).trans
    (add_le_add (abs_sub _ _) (h.subtracted hg hu hs)))).trans ?_
  linarith only [hm,hl,he,hh,mean_le a k,mul_nonneg hk (Real.rpow_pos_of_pos hg (29/16:ℝ)).le]

def physical (h : CheckedColumn a g K k) (hg : 0 < g) (hu : g ≤ 1) (hs : 0 < S)
    (hk : 0 < K) (hc : Covariant Q d) (hm : ‖a.M‖ ≤ K/4*g^(29/16:ℝ))
    (hl : |S*matrixSymbol a.G k| ≤ g^2) : Physical Q d S g K k where
  source := a
  diagonal := a.diagonal hc k
  mean := by linarith only [h.contact,hl]
  total := h.total hg hu hs hm hl
  first := h.estimate.first hg hu hs
  second := h.split.second_bound hg hu hk (h.estimate.second hg hu hs)
  tail := h.estimate.tail hg hu hs
  product := h.split.product_bound hg hu hk (h.estimate.second hg hu hs)

end CheckedColumn

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (f : UnitTorusL2) (R : Ω → UnitTorusOperator) (g K δ : ℝ)

structure PrefixData where
  N : ℝ
  L : ℝ
  p : Record.Point N L
  coupling : p.g = g
  unmasked : R =ᵐ[(Q : Measure Ω)] RecordContour.original p φ W
  y : Contact Ω δ
  stop : Stopped p φ W y f K
  shifts : stop.Shifts
  short : y.S ≤ Real.exp (-2*δ*N)
  price : 2*Real.exp (1/2)+1+auxCost f (contactBound δ) ≤ K
  G : KineticMatrix
  cube : matrixCube G (1/8)
  principal : y.a.D = (matrixHeat G cube).D
  mean : ‖(y.source Q G cube principal).M‖ ≤ K/4*g^(29/16:ℝ)
  waves : ∀ k ∈ lowBox g, CheckedColumn (y.source Q G cube principal) g K k

variable {φ W f R g K δ}

theorem PrefixData.length (v : PrefixData φ W f R g K δ) : (g^2)⁻¹ ≤ v.N := by
  have he : v.p.i.y = 2*Real.pi^2 * (v.p.g⁻¹)^2 := v.p.i.reciprocal
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hv := le_mul_of_one_le_left (sq_nonneg v.p.g⁻¹) hp
  conv_lhs => rw [← v.coupling,← inv_pow]
  linarith only [v.p.size.upper,hv,he]

theorem prefix_interior (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (PrefixData φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [trial_interior φ W f hf K δ hk hd,lowBox_small hd,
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

end Critical.Trajectory.FirstContact
