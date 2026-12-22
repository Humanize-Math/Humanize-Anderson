import PaperAlignment.CommonAnchorDiagonal

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorHarmonicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}
variable {U : Reference y} {V : Reference z}

local instance commonAnchorHarmonicVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem anchor_continuous (U : Reference y) (w : Space Ω) :
    Continuous (anchorEntry U hσ hu w) := by
  simp_rw [funext (anchor_smear hσ hu U w)]
  exact continuous_const.mul (continuous_physicalHeatSmoothedKernel _ _)

theorem anchor_measurable (U : Reference y) (p : Pair) :
    Measurable (fun w => anchorEntry U hσ hu w p) := by
  simp only [anchorEntry,ContinuousLinearMap.sub_apply]
  exact measurable_const.mul ((innerSL ℂ _).measurable.comp
    ((continuous_id.sub continuous_const).measurable.comp
      (U.measurable.apply_continuousLinearMap _)))

theorem anchor_integrable (U : Reference y) (P : ProbabilityMeasure Ω) (p : Pair) :
    Integrable (fun w => anchorEntry U hσ hu w p) (supply P) :=
  anchorForm_integrable U _ p P

theorem anchor_harmonic (U : Reference y) (hy : U.heat.ω = matrixSymbol G)
    (w : Space Ω) (k : Grid 4) :
    (∫ p, cosine G σ y.S k p * anchorEntry U hσ hu w p ∂ρ) =
      ((y.S^3:ℝ):ℂ)*(damp G σ y.S k:ℂ)*((difference (fun d => U.measureAt U.G d w) k:ℝ):ℂ) := by
  have hi (d : Grid 4) : Integrable (fun p => wave d p * anchorEntry U hσ hu w p) ρ :=
    ((wave_continuous d).mul (anchor_continuous hσ hu U w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let c := (damp G σ y.S k:ℂ)
  have he (p : Pair) : cosine G σ y.S k p * anchorEntry U hσ hu w p =
      c*(wave 0 p * anchorEntry U hσ hu w p) -
        (wave k p * anchorEntry U hσ hu w p + wave (-k) p * anchorEntry U hσ hu w p)/2 := by
    rw [wave_zero,cosine]
    unfold c
    ring
  simp_rw [he]
  rw [integral_sub ((hi _).const_mul _) (((hi _).add'' (hi _)).div_const _),
    integral_const_mul,integral_div,integral_add (hi _) (hi _)]
  simp only [anchor_diagonal,hy,TwoLoop.Physical.symbol_zero,TwoLoop.Physical.symbol_even,
    sub_self,mul_zero,Real.exp_zero,Complex.ofReal_one,difference,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,c,damp]
  ring

variable {hσ : 0 < σ} {hu : σ ≤ 1}

def AnchorShort (U : Reference y) (hσ : 0 < σ) (hu : σ ≤ 1) (r C γ : ℝ) :=
  ∀ (w : Space Ω) (p : Pair) (u : ℝ), u*r ≤ dist p.1 p.2 →
    ‖anchorEntry U hσ hu w p‖ ≤ C*Real.exp (-γ*u)

theorem AnchorShort.bound (h : AnchorShort U hσ hu r C γ) (w : Space Ω) (p : Pair) :
    ‖anchorEntry U hσ hu w p‖ ≤ C := by
  simpa using h w p 0 (by rw [zero_mul]; exact dist_nonneg)

theorem AnchorShort.mixed (h : AnchorShort U hσ hu r C γ) (hc : 0 ≤ C) :
    Force.Mixed (anchorEntry U hσ hu) C :=
  mixed_of_sections _ hc h.bound (anchor_continuous hσ hu U) (anchor_measurable hσ hu U)

def anchorMean (P : ProbabilityMeasure Ω) (U : Reference y)
    (hσ : 0 < σ) (hu : σ ≤ 1) (p : Pair) :=
  ∫ w, anchorEntry U hσ hu w p ∂supply P

theorem AnchorShort.integrable (h : AnchorShort U hσ hu r C γ) (P : ProbabilityMeasure Ω)
    {f : Pair → ℂ} (hf : Continuous f) (hf' : ∀ p, ‖f p‖ ≤ 2) :
    Integrable (Function.uncurry (fun w p => f p * anchorEntry U hσ hu w p))
      ((supply P).prod ρ) := by
  refine .mono' (integrable_const (2*C)) ?_ (.of_forall fun z => ?_)
  · exact ((measurable_uncurry_of_continuous_of_measurable
      (fun w => hf.mul (anchor_continuous hσ hu U w))
      (fun p => measurable_const.mul (anchor_measurable hσ hu U p))).comp measurable_swap).aestronglyMeasurable
  change ‖f z.2 * anchorEntry U hσ hu z.1 z.2‖ ≤ 2*C
  rw [norm_mul]
  exact mul_le_mul (hf' _) (h.bound _ _) (norm_nonneg _) (by norm_num)

end Comparison
end Critical.Shield.Reset
