import Critical.Uniqueness
import Critical.ProbabilityComplete
import PaperAlignment.BoundedChange
import Critical.Assembly

noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical.Paper.BL
local instance paperBLFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {K : Type*} [TopologicalSpace K]
    (S : Scheme Cutoff K (ScaledLP Fourier))

attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000

variable {u : ℝ} {U : Type*} [MeasurableSpace U] {Q : ProbabilityMeasure U}

/-- The finite data, rate and compact test sets are unchanged. Only the law metric
is transported to the bounded Lipschitz distance used in the paper. -/
def localEstimates (h : LocalEstimates φ W ScaledLP.homeo S u Q) :
    LocalEstimates φ W homeo (scheme S) u Q :=
  changeEstimates φ W S ScaledLP.homeo homeo eval_equiv control h

theorem finite_estimates (h : LocalEstimates φ W ScaledLP.homeo S u Q) :
    PhysicalEstimates φ W homeo (scheme S) u :=
  physical_estimates φ W homeo (scheme S) (localEstimates φ W S h)

theorem transfer [CompactSpace K] [FirstCountableTopology K]
    (h : LocalEstimates φ W ScaledLP.homeo S u Q) :
    ∃ ν, WindowLimit φ W u ν := by
  letI := levyProkhorov_complete Fourier
  exact critical_window_16 φ W homeo (scheme S) (finite_estimates φ W S h)

end Critical.Paper.BL
