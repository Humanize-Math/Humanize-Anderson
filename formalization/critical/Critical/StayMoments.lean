import Critical.StayGrid
import Critical.StaySecond
import Critical.StayWick
import Critical.StayMultiplierMean

/-! First contact in terms of the centered Fourier entries of W.
The low waves share one scalar condition at zero momentum. -/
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

def fourthCost (D c : ℝ) := D + D*(2*greenCost c + (greenCost c)^2)

structure Moments (a : Source Q d S) (g K : ℝ) where
  D : ℝ
  L : ℝ
  c : ℝ
  smooth : a.SmoothMean g K
  contact : (4+L*greenCost c)*g^2 ≤ |a.μ 0|
  allowance : 4*(fourthCost D c*greenCost c+1) ≤ K
  cpos : 0 < c
  large : 1 ≤ D
  positive : 0 ≤ L
  dominates : L ≤ Real.sqrt D
  second : ∀ p q, (∫ x, ‖a.coeff p q x‖^2 ∂(Q : Measure Ω)) ≤
    L*g^2*S^2*pairWeight c S a.G p*pairWeight c S a.G q
  cumulant : ∀ k ∈ lowBox g, ∀ l i j, ‖a.connected k l i j‖ ≤
    D*g^(63/16:ℝ)*S^6*pairWeight c S a.G l*pairWeight c S a.G i*pairWeight c S a.G j
  split : ∀ k ∈ lowBox g, a.Split g K k

namespace Moments
variable (h : Moments a g K)

private theorem variance_mono {F : Ω → UnitTorusL2} {B C : Grid 4 → ℝ}
    (h : Variance Q F B) (hc : ∀ j, B j ≤ C j) : Variance Q F C :=
  ⟨h.integrable,fun j => (h.bound j).trans (hc j)⟩

def estimate (h : Moments a g K) (hg : 0 < g) (hu : g ≤ 1) (hs : 0 < S)
    (hc : Covariant Q d) {B : ℝ} (hb : ∀ x, ‖a.W x‖ ≤ B)
    (k : Grid 4) (hk : k ∈ lowBox g) : a.Estimates g K k := by
  have w : a.Wick g h.c h.D k :=
    Source.Wick.of_bounded h.cpos h.large hb (fun p q => (h.second p q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.dominates (sq_nonneg _)) (sq_nonneg _))
        (Real.exp_pos _).le) (Real.exp_pos _).le)) (h.cumulant k hk)
  have hd : 0 ≤ h.D := zero_le_one.trans w.large
  have ht := greenCost_nonneg w.cpos
  refine ⟨h.c,fourthCost h.D h.c,w.cpos,by unfold fourthCost; positivity,h.allowance,?_,?_⟩
  · apply variance_mono (w.variance hg hs)
    intro j
    have hu : h.D ≤ fourthCost h.D h.c := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) (sq_nonneg _)) (Real.exp_pos _).le
  · apply variance_mono (a.y_variance k hg hs hu hc hb w.cpos hd (w.bound hc hg hs))
    intro j
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hd)
        (Real.rpow_nonneg hg.le _)) (sq_nonneg _)) (Real.exp_pos _).le

/-- The threshold at contact uses the two-point constant alone. The
fourth cumulant bound is allowed to depend on that threshold. -/
theorem shift_bound (h : Moments a g K) (hg : 0 < g) (hu : g ≤ 1) (hs : 0 < S)
    {k : Grid 4} (m : a.Estimates g K k) :
    |a.z g k| ≤ h.L*greenCost h.c*g^2 := by
  let F (j : Grid 4) := h.L*g^2*S^2*pairWeight h.c S a.G j
  have hv : Variance Q (fun x => a.W x (torusOperatorMode 1 k)) F := by
    refine ⟨m.hw.integrable,?_⟩
    intro j
    simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    have hl := h.positive
    exact (h.second j k).trans (mul_le_of_le_one_right
      (by unfold pairWeight; positivity) (pairWeight_le h.cpos a.cube hs k))
  have he (t : Finset (Grid 4)) : (∑ j ∈ t, greenSymbol a.G S g j * F j) ≤
      h.L*greenCost h.c*g^2 := by
    have hh := mul_le_mul_of_nonneg_left (green_sums h.cpos a.cube hs hg hu t).1
      (mul_nonneg h.positive (sq_nonneg g))
    refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold F pairWeight; ring
  obtain ⟨hn,hb⟩ := a.z_bound hg hs k hv he
  rwa [abs_of_nonneg hn]

def checked (h : Moments a g K) (hg : 0 < g) (hu : g ≤ 1) (hs : 0 < S)
    (ht : S ≤ g^4) (hK : 0 < K) (hc : Covariant Q d)
    {B : ℝ} (hb : ∀ x, ‖a.W x‖ ≤ B) (k : Grid 4) (hk : k ∈ lowBox g) :
    CheckedColumn a g K k where
  estimate := h.estimate hg hu hs hc hb k hk
  split := h.split k hk
  contact := by
    have hz := h.shift_bound hg hu hs (h.estimate hg hu hs hc hb k hk)
    have hl := (h.smooth.bounds hc hg hu hs ht hK).2 k hk
    have he := abs_sub_abs_le_abs_sub (a.μ 0) (a.μ k)
    rw [abs_sub_comm] at hl
    linarith only [h.contact,hl,he,hz]

end Moments

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
  (f : UnitTorusL2) (R : Ω → UnitTorusOperator) (g K δ : ℝ)

structure Evidence where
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
  moments : Moments (y.source Q G cube principal) g K

variable {φ W f R g K δ}

theorem evidence_interior (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω))
    (f : UnitTorusL2) (hf : RealProbe f) (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ R, Nonempty (Evidence φ W f R g K δ) →
      ∃ d, Nonempty (Interior Q d R f g K) := by
  filter_upwards [prefix_interior φ W f hf K δ hk hd,stays_budget hk hd,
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

end Critical.Trajectory.FirstContact
