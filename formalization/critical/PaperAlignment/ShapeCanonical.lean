import PaperAlignment.ShapeFamily
import PaperAlignment.Edition
import PaperAlignment.ShapeWidth

/-! A choice of the *actual* law of Theorem 1.1 at every parameter. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open TwoLoop.Return.FinitePart
variable {Y : Type*} [MeasurableSpace Y]
  {Q : ProbabilityMeasure Y} {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)}

def laws (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) :=
  Classical.choose (Paper.critical_window φ W u).exists

theorem family (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) :
    KernelFamily φ W u (laws φ W u) :=
  Classical.choose_spec (Paper.critical_window φ W u).exists

def criticalLaw (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :=
  corrected (laws φ W) (correction φ)

theorem at_parameter (θ : ℝ) :
    Paper.Edition.Conclusions φ W (θ-correction φ) (criticalLaw φ W θ) :=
  by
    obtain ⟨ν,hν,_⟩ := Paper.Edition.theorem_1_1 φ W (θ-correction φ)
    rw [show criticalLaw φ W θ = ν from (family φ W _).independent hν.1]
    exact hν

theorem same_shape (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) :
    criticalLaw φ W = criticalLaw φ V := by
  funext θ
  exact (family φ W _).independent (family φ V _)

theorem dilate (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)) {a : ℝ} (ha : 0 < a) :
    criticalLaw (scaled φ ha) V = criticalLaw φ W :=
  dilation_corrected ha (family _ V) (family φ W)

theorem continuous_laws {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => orderLaw t (criticalLaw φ W p.1 p.2)) :=
  joint_corrected (family φ W) ht

theorem zero_center (θ : ℝ) :
    Profile (score ∘ criticalLaw φ W θ) ∧ center (score ∘ criticalLaw φ W θ) = 0 :=
  centered (family φ W _).windowLimit

theorem compare_shapes {θ : ℝ}
    (hl : VaryEndpoint.Limit ψ W (θ-correction ψ) (criticalLaw ψ W θ))
    (hc : Comparison φ ψ W (θ-correction φ) (θ-correction ψ)) :
    criticalLaw φ V θ = criticalLaw ψ W θ :=
  compare (family φ V) (family ψ W) hl hc

end Critical.Shape
