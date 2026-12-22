import PaperAlignment.CommonFaceRadial
import FixedMass.PhysicalMarkedMiddleChain

/-! Deterministic control of the kinetic coordinate by physical spatial decay. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance faceUniformUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 860000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance faceUniformProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


variable {U : Reference y}


open TwoLoop.Return

def faceKinetic (P : ProbabilityMeasure Ω) (U : Reference y) : KineticMatrix :=
  U.G + TwoLoop.Physical.matrix (U.modeAverage P U.G)

def faceVariance (P : ProbabilityMeasure Ω) (U : Reference y) : ℝ :=
  ProbabilityTheory.variance (U.measureAt U.G 0) (supply P)

def faceClock (P : ProbabilityMeasure Ω) (U : Reference y) : ℝ :=
  Real.sqrt (faceKinetic P U).det / (d₀*faceVariance P U)

theorem measured_face_size (P : ProbabilityMeasure Ω) (U : Reference y) (f : Grid 4 → ℝ)
    (h : ∀ k, |difference (U.modeAverage P U.G) k| ≤ f k) (u v : Fin 4) :
    |faceKinetic P U u v| ≤ 2 + matrixPrice f := by
  have he : |U.G u v| ≤ 2 := by
    have hh := abs_le.mp (U.cube u v)
    rw [Matrix.one_apply] at hh
    split at hh <;> rw [abs_le] <;> constructor <;> linarith only [hh]
  have h₀ : TwoLoop.Physical.matrix 0 u v = 0 := by
    simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract,
      TwoLoop.Physical.diff,Pi.zero_apply,add_zero,zero_div,sub_zero,ite_self]
  have hh := matrix_comparison (U.modeAverage P U.G) 0 f (fun k => by simpa [difference] using h k) u v
  rw [h₀,sub_zero] at hh
  rw [faceKinetic,Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add he (hh.trans (price_uniform _ _ _)))

theorem face_size (P : ProbabilityMeasure Ω) (hβ : 0 < β) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ M in atTop,
      ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
        {a : Course (Space Ω) m} {i : ℕ} {x : Trajectory.Body}
        {B J t : ℝ} {y : Contact (Space Ω) β},
        StripChoice W φ m B M x a → Trajectory.Body.Safe β J M x →
        Face a t i → Solution a i t y → t ≤ -β*M →
        ∀ (U : Reference y),
        ∀ u v : Fin 4, |faceKinetic P U u v| ≤ R := by
  obtain ⟨C,γ,hC,hγ,h⟩ := paper_anchor_heat_tail P hβ hσ hu
  obtain ⟨A,hA,h'⟩ := anchored_bound P hγ hC
  refine ⟨2 + matrixPrice (capPrice C γ A),by unfold matrixPrice; positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with M hh hM
  intro W φ q m a i x B J t y ha hx hf hy ht U
  obtain ⟨G,hG,he,hs,_⟩ := ha.prepared hx hf hy
  have ht₀ := ht.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hM)
  have ht₁ : Real.exp t^2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ht₀)
  have hl : AnchorShort U hσ hu (Real.exp t) C γ := hh ha hx hf hy ht U

  exact measured_face_size P U _ (h' hl (Real.exp_pos _) ht₁ hs U.cube rfl)

end Comparison
end Critical.Shield.Reset
