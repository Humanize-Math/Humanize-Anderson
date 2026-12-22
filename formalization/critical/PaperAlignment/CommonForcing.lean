import PaperAlignment.CommonDecay
import Critical.SpatialForcing

/-! The positive smoothing width can be chosen below 1/100. The mass
term in D is removed from the heat so its Fourier symbol at zero is one. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open RealAxis RealAxis.HeatSymbol Decay Decay.MatrixLine
open Trajectory.FirstContact.Contact

namespace MatrixSmoothing
variable {σ S v : ℝ} (a : HeatSymbol)


def legSource (hσ : 0 < σ) (hu : σ ≤ 1) (hS : 0 < S) (x : UnitTorus) :=
  ((S^2:ℝ):ℂ) • leg a hσ hu hS x

def maxSource (σ : ℝ) :=
  256*Real.exp 1*exists_physicalHeatVector_norm_le_inverse.choose^2/σ^3

theorem maxSource_nn (hσ : 0 < σ) : 0 ≤ maxSource σ := by
  unfold maxSource
  positivity

theorem source_size (hσ : 0 < σ) (hu : σ ≤ 1) (hS : 0 < S) (hs : S ≤ 1) (x : UnitTorus) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), ‖legSource a hσ hu hS x y‖ ≤ maxSource σ/S := by
  let t := peel σ S/2
  have ht : 0 < t := half_pos (peel_pos hσ hS)
  have he := (mul_le_of_le_one_left hS.le hu).trans hs
  have hr : t ≤ 1 := by unfold t peel; linarith only [he]
  let T := torusFourierHeat (L:=1) t ht.le
  let k := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ k := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  let f := physicalHeatVector (L:=1) ht
  have hb (y : UnitTorus) : ‖f y‖ ≤ k*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hr y
  have h₁ : T (f x) = physicalHeatVector (peel_pos hσ hS) x := by
    convert physicalHeatVector_add ht ht x using 1
    unfold t
    ring
  let R := reserve a hσ hu hS
  have hR : ‖R‖ ≤ (peel σ S)⁻¹ := torusFourierMultiplier_norm_le _ _ _
  have h₂ : T (R (f x)) = R (T (f x)) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    simp only [T,R,reserve,torusFourierHeat_repr,torusFourierMultiplier_repr]
    ring
  let b := S^2*Real.exp (σ*S)
  have hn : 0 ≤ b := by unfold b; positivity
  have hr' : b ≤ S^2*Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (sq_nonneg _)
  have hm : legSource a hσ hu hS x = T ((b:ℂ) • R (f x)) := by
    rw [legSource,leg,map_smul,h₂,h₁,smul_smul,Complex.ofReal_mul]

  rw [hm]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht ((b:ℂ) • R (f x))] with y hy
  change T _ y = ⟪f y,_⟫_ℂ at hy
  rw [hy]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hn]
  have hv := peel_pos hσ hS
  refine (mul_le_mul (hb y) (mul_le_mul hr' ((R.le_opNorm _).trans (mul_le_mul hR (hb x)
    (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  unfold t k maxSource peel
  field_simp
  ring

theorem source_top (hβ : 0 < β) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {w}, Shield.Spatial.Small w →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β)
        (ω : Space Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w heatCost → ∀ x,
        Shield.Spatial.Top y.b ω (y.G ω (legSource y.a hσ hu y.positive x)) w ξ A := by
  obtain ⟨ξ,A,hξ,hA,h⟩ := Shield.Spatial.top_forcing (Space Ω) hβ (maxSource_nn hσ)
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro w hw G hG y ω ha hs hp x
  apply h hw hG y ω ha hs hp
  have he := source_size y.a hσ hu y.positive
    (hs.trans_le (pow_le_one₀ hw.pos.le hw.unit)) x
  rw [← hs]
  exact he

end MatrixSmoothing
end Critical.Shield.Reset
