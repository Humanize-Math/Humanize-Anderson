import PaperAlignment.VaryEndpointClock
import Critical.RecordShift
import Critical.RecordReality
import Critical.FixedCenter

/-! Real anisotropic cutoff laws on a complete mass line. The record's
auxiliary mass box is allowed to grow, without changing its inverse. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace
local instance endpointFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

structure Frame where
  i : Cutoff
  G : KineticMatrix
  symm : ∀ a b, G a b = G b a
  cube : matrixCube G (1/8)
  band : Record.Corridor i.length i

namespace Frame
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (p : Frame) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def atMass (c L : ℝ) (hc : |c| ≤ L) : Record.Point p.i.length L where
  i := p.i
  G := p.G
  c := c
  symm := p.symm
  cube a b _ := p.cube a b
  size := p.band
  mass := hc.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hc)
    (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) p.i.length_pos.le)))

def point (c : ℝ) := p.atMass c |c| le_rfl

def law (c : ℝ) : Law := (p.point c).law φ W

def value (c : ℝ) (x : Ω) : UnitTorusOperator :=
  (p.point c).directInverse (φ.sample W p.i.ε x)

theorem inverse_valid (c : ℝ) :
    ∀ᵐ x ∂(P : Measure Ω),
      IsDomainInverse ((p.point c).operator (φ.sample W p.i.ε x)) (p.value φ W c x) :=
  (p.point c).original_inverse φ W

theorem law_eq (c : ℝ) :
    (P : Measure Ω).map (fun x => kernel16 (p.value φ W c x)) =
      (p.law φ W c : Measure Fourier) :=
  (p.point c).original_law φ W

theorem at_one (h : p.G = 1) (c : ℝ) : p.law φ W c = physicalLaw φ W p.i c :=
  (p.point c).identity_law φ W h

theorem real_symmetric (c : ℝ) :
    ∀ᵐ x ∂(p.law φ W c : Measure Fourier), RealSymmetric x :=
  (p.point c).reality φ W

theorem positive (c : ℝ) : 0 < score (p.law φ W c) := by
  by_contra he
  have hz := score_ae_zero _ he
  rw [← p.law_eq φ W c] at hz
  obtain ⟨x,hx,hx'⟩ := ((p.inverse_valid φ W c).and
    (ae_of_ae_map (p := fun v => v = 0)
      ((p.point c).original_measurable φ W).aemeasurable hz)).exists
  exact kernel16_ne_zero hx hx'

def g := coupling p.i.strength p.i.ε

theorem g_pos : 0 < p.g := (p.point 0).g_positive

theorem mass_law (c : ℝ) :
    p.law φ W c = CoarseShift.massLaw P ((p.point 0).massVersion_measurable φ W) p.g c := by
  let a := p.atMass 0 |c| (by simp)
  exact a.massLaw_eq (p.point c) φ W rfl rfl

theorem score_change (c d : ℝ) :
    |score (p.law φ W (c+d)) - score (p.law φ W c)| ≤
      2 * GaussianShift.peak * |d/p.g| := by
  rw [p.mass_law φ W (c+d),p.mass_law φ W c]
  let K := (p.point 0).massVersion_measurable φ W
  have hz := CoarseShift.mass_translate P K p.g_pos.ne' c 0
  rw [add_zero,zero_div,neg_zero] at hz
  rw [CoarseShift.mass_translate P K p.g_pos.ne',hz]
  simpa only [abs_neg] using CoarseShift.test P _ detector_cont.measurable
    (fun x => by simpa only [Real.norm_eq_abs] using detector_bound x) (-(d/p.g))

theorem continuous_score : Continuous (score ∘ p.law φ W) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h : Continuous (fun x : ℝ => 2 * GaussianShift.peak * |(x-c)/p.g|) := by fun_prop
  have ht := h.tendsto c
  simp only [sub_self,zero_div,abs_zero,mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun x => ?_) ht
  rw [Real.norm_eq_abs]
  simpa only [Function.comp_apply,show c+(x-c)=x by ring] using p.score_change φ W c (x-c)

def referenceMass := center (score ∘ p.law φ W)

theorem center_one (h : p.G = 1) :
    p.referenceMass φ W = Critical.referenceMass φ W p.i := by
  rw [referenceMass,funext (p.at_one φ W h)]
  rfl

end Frame
end Critical.VaryEndpoint
