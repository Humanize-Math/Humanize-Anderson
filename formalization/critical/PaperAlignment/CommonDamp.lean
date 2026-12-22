import PaperAlignment.CommonMask
import PaperAlignment.CommonSpread

/-! Deterministic off-center bound on the solution after any earlier truncated heat. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

variable {J : ℝ}

open MatrixSmoothing
variable {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)


theorem envelope_algebra {c D T : ℝ} (hβ : 0 < β) (hb : β ≤ 1) (hc : 0 < c)
    (hD : 0 ≤ D) (hT : 0 ≤ T) :
    ∀ᶠ M : ℝ in atTop, ∀ {w τ n R d : ℝ}, 0 < w → w ≤ 1 → Real.exp (-6*M) ≤ τ →
      0 < n → n ≤ M → 0 ≤ d → R ≤ T*n^4 + 25^4*Real.exp (β*M/200) →
      R ≤ D*n^2*(w^2/τ)*Real.exp (-c*d) →
      R ≤ Real.exp (β*M/50)*Real.exp (-(β*c/1000)*d) := by
  filter_upwards [eventually_poly (by positivity : 0 < β/200) 4 T,
    eventually_poly (by norm_num : (0:ℝ) < 1) 2 D,
    eventually_poly (by positivity : 0 < β/200) 0 (1+25^4),
    eventually_ge_atTop (0:ℝ)] with M h₁ h₂ h₃ hM
  intro w τ n R d hw hw' hτ hn hn' hd hr he
  rw [←Real.exp_add]
  have hτ' := (Real.exp_pos _).trans_le hτ
  have hn₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hn' 2) hD
  have hn₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hn' 4) hT
  have hβM := mul_nonneg hβ.le hM
  rw [one_mul] at h₂
  rw [pow_zero,mul_one] at h₃
  rcases le_total (c*d) (8*M) with h|h
  · have hh : T*n^4 ≤ Real.exp (β*M/200) := (hn₄.trans h₁).trans_eq (by ring_nf)
    refine hr.trans ((add_le_add hh le_rfl).trans ?_)
    rw [←one_add_mul]
    refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [hβM,mul_le_mul_of_nonneg_left h hβ.le]
  · have hx : w^2/τ ≤ Real.exp (6*M) := by
      refine (div_le_div_of_nonneg_right (pow_le_one₀ hw.le hw' (n := 2)) hτ'.le).trans
        ((div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) hτ).trans_eq ?_)
      rw [one_div,← Real.exp_neg]
      ring_nf
    refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul (hn₂.trans h₂)
      hx (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_)
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [hM,h,hβM,mul_le_of_le_one_left (mul_nonneg hc.le hd) hb]

end Critical.Shield.Spatial
