import Critical.BornEnergy

/-! Complex linear combinations of Fourier modes admit two
real white-noise tests on the original probability space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance trialGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
variable {X Y : Ω → ℂ}
local instance trialGaussianVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

def LinearTest (X : Ω → ℂ) : Prop :=
  ∃ v w : RealTorusL2, X =ᵐ[μ] mixed W v w

theorem mode_test : LinearTest W (ξ φ W i k) :=
  ⟨_,_,(mode_eq W φ i k).symm⟩

variable {W}

theorem LinearTest.zero : LinearTest W (fun _ => 0) := by
  refine ⟨0,0,?_⟩
  filter_upwards [whiteNoise_ae_evaluate_real_smul W 0 0] with z hz
  simp at hz
  simp [mixed,mix,lift,← hz]

theorem LinearTest.add (h : LinearTest W X) (k : LinearTest W Y) :
    LinearTest W (fun z => X z+Y z) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := k
  refine ⟨a+c,b+d,?_⟩
  filter_upwards [ha,hc,whiteNoise_ae_evaluate_add W a c,whiteNoise_ae_evaluate_add W b d]
    with z he hf hr hi
  rw [he,hf]
  simp only [mixed,mix,lift,← hr,← hi,Complex.ofReal_add]
  ring

theorem LinearTest.mul (h : LinearTest W X) (c : ℂ) :
    LinearTest W (fun z => c*X z) := by
  obtain ⟨a,b,ha⟩ := h
  refine ⟨c.re • a + (-c.im) • b,c.im • a + c.re • b,?_⟩
  filter_upwards [ha,
    whiteNoise_ae_evaluate_add W (c.re • a) ((-c.im) • b),
    whiteNoise_ae_evaluate_add W (c.im • a) (c.re • b),
    whiteNoise_ae_evaluate_real_smul W c.re a,whiteNoise_ae_evaluate_real_smul W (-c.im) b,
    whiteNoise_ae_evaluate_real_smul W c.im a,whiteNoise_ae_evaluate_real_smul W c.re b]
    with z he hr hi h₁ h₂ h₃ h₄
  rw [he]
  simp only [mixed,mix,lift,← hr,← hi,← h₁,← h₂,← h₃,← h₄]
  apply Complex.ext <;> simp <;> ring

theorem LinearTest.sum {ι : Type*} (s : Finset ι) {U : ι → Ω → ℂ}
    (h : ∀ j, LinearTest W (U j)) :
    LinearTest W (fun z => ∑ j ∈ s, U j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LinearTest.zero (W := W))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end Critical.Trajectory.FirstContact.Outer
