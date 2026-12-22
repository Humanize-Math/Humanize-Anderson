import PaperAlignment.VaryEndpointWindow
import Critical.OuterLocalization

/-! Exterior escape is uniform over the entire kinetic cube and all
cutoffs in the reciprocal corridor. No centered mass is required. -/
noncomputable section
namespace Critical.VaryEndpoint.Frame
open PAM4D FixedMass MeasureTheory Modes Filter Topology Trajectory.FirstContact
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance endpointExteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (p : Frame) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))


open Trajectory

def Exterior (c : ℝ) : Prop :=
  (Outer.threshold φ + 1)*p.g^2 / p.i.ε^2 ≤ |c-1|

theorem exterior_diagonal {w : Grid 4 → ℂ} (hw : FourierForm.Bounded w) (hr : FourierForm.flip w = w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p : Frame, p.i.length = N → ∀ c, p.Exterior φ c →
      probeTest (p.law φ W c) MatrixProbe.diag w < ε := by
  obtain ⟨f,_,hr',hs,hf⟩ := FourierForm.physical_probe hw hr
  have hp : RealProbe f := ⟨hr',hs⟩
  filter_upwards [Outer.recorded_localization φ W hp hε] with N hn p he c hc
  subst N
  have hq : probeTest (p.law φ W c) MatrixProbe.diag w =
      1 - M P (realEntry (p.value φ W c) f) :=
    probeTest_eq (R := p.value φ W c) hw hf ((p.point c).original_measurable φ W).aemeasurable (p.law_eq φ W c)
  rw [hq]
  exact lt_of_not_ge fun h => (not_lt.mpr hc) (hn (p.point c) h)

variable {x : ℕ → Frame} {c : ℕ → ℝ}
    (hl : Tendsto (fun n => (x n).i.length) atTop atTop)
    (hc : ∀ᶠ n in atTop, (x n).Exterior φ (c n))

include hl hc

theorem exterior_test (z : MatrixProbe.Space) :
    Tendsto (fun n => probeTest ((x n).law φ W (c n)) MatrixProbe.q z)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h (j : Fin 4) := exterior_diagonal φ W (MatrixProbe.tests_bounded z j)
    (MatrixProbe.tests_real z j) (show 0 < ε/4 by positivity)
  filter_upwards [hl.eventually (eventually_all.mpr h),hc] with n hn hc'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ probeTest _ _ _ from
    integral_nonneg fun _ => quadraticDetector_nonneg _)]
  by_contra! hle
  obtain ⟨j,hj⟩ := MatrixProbe.select z ((x n).real_symmetric φ W (c n)) hle
  exact not_lt.mpr hj (hn j _ rfl _ hc')

theorem exterior_escape :
    Tendsto (fun n => score ((x n).law φ W (c n))) atTop (𝓝 0) := by
  exact quadratic_escape (fun n => (x n).law φ W (c n)) (MatrixProbe.law : Measure _)
    MatrixProbe.q MatrixProbe.measurable (by norm_num : (1:ℝ) ≤ 9)
    (fun _ => .of_forall MatrixProbe.moments) (.of_forall fun z => exterior_test φ W hl hc z)

theorem exterior_probability {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (P : Measure Ω).real
      {y | δ ≤ ‖to94 (kernel16 ((x n).value φ W (c n) y))‖}) atTop (𝓝 0) := by
  have he := Critical.escape_probability (μ := fun n => (x n).law φ W (c n))
    (exterior_escape φ W hl hc) hd
  have hm : MeasurableSet {y : Fourier | δ ≤ ‖to94 y‖} :=
    measurableSet_le measurable_const (lower_continuous _).norm.measurable
  refine he.congr' (.of_forall fun n => ?_)
  have hk : Measurable (fun y => kernel16 ((x n).value φ W (c n) y)) :=
    ((x n).point (c n)).original_measurable φ W
  rw [Measure.real,← (x n).law_eq φ W (c n),Measure.map_apply hk hm]
  rfl

omit hl hc in
theorem uniform_exterior {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ p : Frame, N ≤ p.i.length → ∀ c, p.Exterior φ c →
      score (p.law φ W c) < δ := by
  rw [eventually_atTop]
  by_contra! h
  have he (n : ℕ) := h (n:ℝ)
  choose L hL x hx c hc hv using he
  have ht := tendsto_atTop_mono (fun n => (hL n).trans (hx n)) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := ((exterior_escape φ W ht (.of_forall hc)).eventually (gt_mem_nhds hd)).exists
  exact not_lt.mpr (hv n) hn

end Critical.VaryEndpoint.Frame
