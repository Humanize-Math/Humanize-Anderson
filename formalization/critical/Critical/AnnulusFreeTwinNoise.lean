import Critical.AnnulusEssential
import Critical.AnnulusFreeProbeLaw
import Critical.AnnulusFreeTwinLarge

noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance whirlTubeBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
open Shield.Alarm.OffBall Cylindrical Cylindrical.Local Cylindrical.Channel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n k : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "γ" => gaussianReal 0 1

def normal256 := (eLpNorm id 256 (γ)).toReal

theorem scalar_256 (f : Directions n) (hf : ‖f‖ = 1) :
    Even.Bound (ν₀) 256 (scalarSample W f) normal256 := by
  have hg : MemLp (id : ℝ → ℝ) 256 (γ) := by
    convert standard_moments 256 using 1
  have he := eLpNorm_comp_measurePreserving (p:=256) hg.aestronglyMeasurable (scalar_law W f hf)
  refine ⟨ENNReal.toReal_nonneg,(scalar_law W f hf).measurable.aestronglyMeasurable,?_⟩
  rw [normal256,ENNReal.ofReal_toReal hg.2.ne,Nat.cast_ofNat]
  exact he.le

theorem cost_total {A N H g d₀ : ℝ} (hn : 64 ≤ N) (ha : N ≤ A)
    (hh : 0 ≤ H) (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |d₀|)
    (h₁ : normal256 ≤ N) (h₂ : Turn.stop ≤ N) (ho : (n:ℝ) ≤ Real.exp A) :
    |d₀⁻¹| *((Fintype.card (Cell n):ℝ)*
        (Turn.stop*(2*Real.exp (10*A)*(Real.exp (13*A)*H))*normal256 +
          2*Real.exp (10*A)*(Real.exp (13*A)*H))) ≤ Real.exp (36*A)*H := by
  have hp : 0 < A := by linarith
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have h₀ : 0 ≤ normal256 := ENNReal.toReal_nonneg
  have hu := Turn.stop_nonneg
  have h₃ : |d₀⁻¹| ≤ 4*A := by
    rw [abs_inv,← one_div,div_le_iff₀ (by linarith)]
    nlinarith only [hx,mul_le_mul_of_nonneg_left hd hp.le]
  have hc : (Fintype.card (Cell n):ℝ) = (n:ℝ)^4 := by
    simp only [Cell,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have h₁' := h₁.trans (ha.trans he)
  have h₂' := h₂.trans (ha.trans he)
  rw [hc]
  calc
    _ ≤ 4*Real.exp A*((Real.exp A)^4*
        (Real.exp A*(2*Real.exp (10*A)*(Real.exp (13*A)*H))*Real.exp A +
          2*Real.exp (10*A)*(Real.exp (13*A)*H))) := by
      have h₄ := h₃.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
      gcongr
    _ = (8*Real.exp (30*A) + 8*Real.exp (28*A))*H := by
      rw [show 30*A = 4*A + (A + A + A + 10*A + 13*A) by ring,
        show 28*A = 4*A + (A + 10*A + 13*A) by ring]
      simp only [Real.exp_add]
      rw [show Real.exp (4*A) = (Real.exp A)^4 by rw [←Real.exp_nat_mul];norm_num]
      ring
    _ ≤ 16*Real.exp (30*A)*H := by
      apply mul_le_mul_of_nonneg_right _ hh
      linarith only [Real.exp_le_exp.mpr (show 28*A ≤ 30*A by linarith)]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hh
      rw [show 36*A = A + 35*A by ring,Real.exp_add]
      apply mul_le_mul (by linarith only [hn,ha,he]) _ (Real.exp_pos _).le (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by linarith)

end Critical.Tangent.FreeSum
