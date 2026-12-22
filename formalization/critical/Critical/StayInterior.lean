import Critical.StayMoments
import Critical.StayAnchored
import Critical.StayDivision
import Critical.StayMaximum

/-! Uniform numerical data for the first contact. The two-point
envelope fixes the contact threshold before one has to choose the
fourth-order and high-moment allowances. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g K : ℝ} {a : Source Q d S}

/-- Scalar mass with the constant heat multiplier undone. -/
def scalarMass (a : Source Q d S) := Real.exp S * a.μ 0

structure InteriorKernels (a : Source Q d S) (g K : ℝ) where
  c : ℝ
  L : ℝ
  D : ℝ
  positive : 0 < c
  nonneg : 0 ≤ L
  large : 1 ≤ D
  dominates : L^2 ≤ D
  allowance : 4*(fourthCost D c*greenCost c+1) ≤ K
  contact : 2*(4+L*greenCost c)*g^2 ≤ |scalarMass a|
  smooth : a.SmoothMean g K
  joint : a.Anchored g c L D
  kernel : a.Kernel g
  rows : kernel.Rows K

def InteriorKernels.moments (h : InteriorKernels a g K)
    (hs : 0 < S) (ht : S ≤ 1/2) (hg : 0 < g) :
    Moments a g K where
  D := h.D
  L := h.L
  c := h.c
  smooth := h.smooth
  contact := by
    have hu : Real.exp S ≤ 2 := by
      have he := Real.add_one_le_exp (-S)
      have hr : 1/2 ≤ Real.exp (-S) := by linarith
      have hb := mul_le_mul_of_nonneg_right hr (Real.exp_pos S).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hb
      linarith only [hb]
    have hc := h.contact
    rw [scalarMass,abs_mul,abs_of_pos (Real.exp_pos S)] at hc
    linarith only [hc,mul_le_mul_of_nonneg_right hu (abs_nonneg (a.μ 0))]
  allowance := h.allowance
  cpos := h.positive
  large := h.large
  positive := h.nonneg
  dominates := Real.le_sqrt_of_sq_le h.dominates
  second := h.joint.second hs h.positive
  cumulant := h.joint.cumulant hs h.positive
  split k _ := h.rows.split hg hs (Source.heat_maximum _ _) k

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (f : UnitTorusL2) (R : Ω → UnitTorusOperator) (g K δ : ℝ)

structure KernelEvidence where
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
  kernels : InteriorKernels (y.source Q G cube principal) g K

variable {φ W f R g K δ}

theorem kernels_interior (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (KernelEvidence φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [evidence_interior φ W f hf K δ hk hd,stays_budget hk hd,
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
