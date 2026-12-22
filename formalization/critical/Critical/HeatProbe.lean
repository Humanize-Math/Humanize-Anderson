import Critical.ChartTests
import Critical.HeatProbeBounds

/-!
# The real short-time probe of Section 13

Synthesize the vector from the anisotropic heat coefficients at the
recorded matrix. Its translation bound and Sobolev bound use constants
independent of both the point in the box and the test scale.
-/
noncomputable section
namespace Critical.ShortTest
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1)

/-- Inverse Fourier transform in the same Hilbert space as the resolvent. -/
def heatVector (z : Record.Box) : UnitTorusL2 :=
  let c (k : Grid 4) := (heatProbe w z k : ℂ)
  have hs : Summable (fun k => ‖c k‖) := by
    simpa [c,Complex.norm_real,Real.norm_eq_abs] using heatProbe_summable_weighted hw h₁ z 0
  have hl : Memℓp c 1 := memℓp_gen (by simpa using hs)
  let x : lp (fun _ : Grid 4 => ℂ) 2 := ⟨c,hl.of_exponent_ge (by norm_num)⟩
  (torusOperatorFourierBasis 1).repr.symm x

theorem heatVector_repr (z : Record.Box) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (heatVector hw h₁ z) k = (heatProbe w z k : ℂ) := by
  unfold heatVector
  dsimp only
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem heatVector_smooth (z : Record.Box) : SmoothReal (heatVector hw h₁ z) := by
  refine ⟨?_,fun n => ?_⟩
  · let f := heatVector hw h₁ z
    have hf : ∀ k, (torusOperatorFourierBasis 1).repr f k = (heatProbe w z k : ℂ) :=
      heatVector_repr hw h₁ z
    have hj : unitTorusL2Conjugation f = f := by
      apply (torusOperatorFourierBasis 1).repr.injective
      ext k
      have hc := unitTorusL2Conjugation_inner (torusOperatorMode 1 (-k)) f
      rw [unitTorusL2Conjugation_mode,neg_neg] at hc
      have hv (l : Grid 4) : ⟪torusOperatorMode 1 l, f⟫_ℂ = (heatProbe w z l : ℂ) := by
        simpa only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] using hf l
      rw [hf,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
        hc,hv,heatProbe_neg,Complex.conj_ofReal]
    filter_upwards [unitTorusL2Conjugation_coe f] with x hx
    rw [hj] at hx
    have hi := congrArg Complex.im hx
    rw [Complex.conj_im] at hi
    change (f x).im = 0
    linarith only [hi]
  · simp_rw [heatVector_repr,Complex.norm_real,Real.norm_eq_abs]
    exact heatProbe_summable_weighted hw h₁ z n

theorem heatVector_size (z : Record.Box) :
    ‖heatVector hw h₁ z‖^2 = ∑' k, (heatProbe w z k)^2 := by
  simpa [heatVector_repr,Complex.norm_real,Real.norm_eq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)
      ((torusOperatorFourierBasis 1).repr (heatVector hw h₁ z))

def heatB : ℝ := heatProbe_bounds.choose
def heatC : ℝ := heatProbe_bounds.choose_spec.choose
theorem heatB_nonneg : 0 ≤ heatB := heatProbe_bounds.choose_spec.choose_spec.1
theorem heatC_nonneg : 0 ≤ heatC := heatProbe_bounds.choose_spec.choose_spec.2.1

include hw h₁ in
private theorem estimates (z : Record.Box) :
    (∀ k, (heatProbe w z k)^2 ≤ heatB*w^4) ∧
    (∑' k, (heatProbe w z k)^2) ≤ heatC ∧
    (∑' k, (1+frequency k)^16 * (heatProbe w z k)^2) ≤ heatC * w⁻¹^32 :=
  heatProbe_bounds.choose_spec.choose_spec.2.2 hw h₁ z

def heatFamily : Family Record.Box w heatC where
  f := heatVector hw h₁
  wpos := hw
  smooth := heatVector_smooth hw h₁
  modes k := by
    simp_rw [heatVector_repr]
    exact Complex.continuous_ofReal.comp (heatProbe_continuous _ _)
  envelope := by
    simp_rw [heatVector_repr,Complex.norm_real,Real.norm_eq_abs]
    exact heatProbe_majorant hw h₁
  size z := (heatVector_size hw h₁ z).trans_le (estimates hw h₁ z).2.1
  moment z := by
    simp_rw [heatVector_repr,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (estimates hw h₁ z).2.2
  B := heatB
  Bpos := heatB_nonneg
  frame z k := by
    rw [heatVector_repr,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (estimates hw h₁ z).1 k

theorem heatFamily_B : (heatFamily hw h₁).B = heatB := rfl

theorem heatFamily_repr (z : Record.Box) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((heatFamily hw h₁).f z) k = (heatProbe w z k : ℂ) :=
  heatVector_repr hw h₁ z k

theorem exists_heatFamily :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
      ∃ f : Family Record.Box w C, f.B = B ∧ ∀ z k,
        (torusOperatorFourierBasis 1).repr (f.f z) k = (heatProbe w z k : ℂ) :=
  ⟨heatB,heatC,heatB_nonneg,heatC_nonneg,fun hp h =>
    ⟨heatFamily hp h,heatFamily_B hp h,heatFamily_repr hp h⟩⟩

def dyadicHeat {r : ℝ} (hr : 0 < r) (j : ℕ) :
    Family Record.Box (Real.exp (-r*scale j)) heatC :=
  heatFamily (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (scale_pos j).le))

end Critical.ShortTest

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

/-- The chart fixes the matrix of the heat probe at every cutoff. -/
def HeatShort : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 m) →
    ∃ (r d ξ : ℝ) (v : BandLimits ξ) (hr : 0 < r),
      18*r < (q.rate/2)/2 ∧ 0 < d ∧ ∀ᶠ j in atTop,
        ∀ᶠ n in atTop, let z := q.testPoint (i n) (a n) j
        ∃ layers : (q.point j z).Layers φ W v.C v.β,
          ∀ hp : Record.Parameters φ W (q.point j z) v.β v.a,
            Nonempty (ShortTest.PhysicalObservation (q.band φ W v j z layers hp)
              ((ShortTest.dyadicHeat hr j).translates z) d)

variable {q φ W u}
theorem HeatShort.short (h : q.HeatShort φ W u) : q.Short φ W u := by
  intro i a m hi ha
  obtain ⟨r,d,ξ,v,hr,hs,hd,hj⟩ := h i a m hi ha
  exact ⟨r,ShortTest.heatC,d,ξ,v,hr,hs,hd,hj.mono fun j hh => ⟨ShortTest.dyadicHeat hr j,hh⟩⟩

end Critical.Trajectory.Chart
