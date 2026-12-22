import PaperAlignment.CommonRadial

/-! Deterministic control of the kinetic coordinate by physical spatial decay. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonMatrixSizeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance commonMatrixSizeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


def matrixPrice (f : Grid 4 → ℝ) :=
  ∑ i : Fin 4, ∑ j : Fin 4, |three f i j|

theorem price_uniform (f : Grid 4 → ℝ) (i j : Fin 4) : three f i j ≤ matrixPrice f := by
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun l => |three f i l|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_)
  exact Finset.single_le_sum (f := fun k => ∑ l : Fin 4, |three f k l|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem measured_size (P : ProbabilityMeasure Ω) (hy : Solution a i t y)
    (Q : KineticMatrix) (hQ : matrixCube Q (1/8)) (f : Grid 4 → ℝ)
    (h : ∀ k, |difference (diagonalMean P y) k| ≤ f k) (u v : Fin 4) :
    |measuredMatrix P a i t Q u v| ≤ 2 + matrixPrice f := by
  have he : |Q u v| ≤ 2 := by
    have hh := abs_le.mp (hQ u v)
    rw [Matrix.one_apply] at hh
    split at hh <;> rw [abs_le] <;> constructor <;> linarith only [hh]
  have h₀ : TwoLoop.Physical.matrix 0 u v = 0 := by
    simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract,
      TwoLoop.Physical.diff,Pi.zero_apply,add_zero,zero_div,sub_zero,ite_self]
  have hh := matrix_comparison (diagonalMean P y) 0 f (fun k => by simpa [difference] using h k) u v
  rw [h₀,sub_zero] at hh
  rw [measuredMatrix,Matrix.add_apply,measured_eq hy P]
  exact (abs_add_le _ _).trans (add_le_add he (hh.trans (price_uniform _ _ _)))

theorem matrix_size (P : ProbabilityMeasure Ω) (hβ : 0 < β) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ M in atTop,
      ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
        {a : Course (Space Ω) m} {i : ℕ} {x : Trajectory.Body}
        {B J t : ℝ} {y : Contact (Space Ω) β},
        StripChoice W φ m B M x a → Trajectory.Body.Safe β J M x →
        Face a t i → Solution a i t y → t ≤ -β*M →
        ∀ {Q : KineticMatrix}, matrixCube Q (1/8) →
        ∀ u v : Fin 4, |measuredMatrix P a i t Q u v| ≤ R := by
  obtain ⟨C,γ,hC,hγ,h⟩ := paper_common_heat_tail P hβ hσ hu
  obtain ⟨A,hA,h'⟩ := measured_bound P hγ hC
  refine ⟨2 + matrixPrice (capPrice C γ A),by unfold matrixPrice; positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with M hh hM
  intro W φ q m a i x B J t y ha hx hf hy ht Q hQ
  obtain ⟨G,hG,he,hs,_⟩ := ha.prepared hx hf hy
  have ht₀ := ht.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hM)
  have ht₁ : Real.exp t^2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ht₀)
  have hl : Short y hσ hu (Real.exp t) C γ := hh ha hx hf hy ht
  exact measured_size P hy Q hQ _ (h' hl (Real.exp_pos _) ht₁ hs hG (by rw [he];rfl))

end Comparison
end Critical.Shield.Reset
