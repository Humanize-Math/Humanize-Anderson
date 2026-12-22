import PaperAlignment.CommonRows
import PaperAlignment.CommonPhysical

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


theorem kernel_decay (hβ : 0 < β) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β)
        (ω : Space Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w heatCost → ∀ p : UnitTorus × UnitTorus,
          ‖paperHeatEntry y hσ hσ' ω p‖ ≤ C*Real.exp (-γ*(dist p.1 p.2/w)) := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := leg_rows (Ω := Ω) (β := β) hσ hσ'
  obtain ⟨κ,hk,hl,hr,hg⟩ := weighted_green (Ω := Space Ω) hβ
    (by unfold heatCost; positivity : 0 ≤ heatCost) hγ
  refine ⟨C^2*Real.exp κ*(2/β+2),2*κ/3,by positivity,by positivity,?_⟩
  intro w hw hu hp G hG y ω ha ht hv p
  let ψ := radial p.1 w κ
  let F := leg y.a hσ hσ' y.positive
  obtain ⟨h₁,h₂,h₃⟩ := hc hw hu hp hk hl hr hG y ha ht p.1 p.2
  have h₄ := hg hw hu hp hG y ω ha ht hv p.1 (F p.2)
  have he : ‖Decay.weight ψ ((y.G ω - y.a.shortGreen y.s) (F p.2))‖ ≤
      (2/β*w^2+2*w^2)*(C/w^4 * Real.exp (-(2*κ/3)*(dist p.1 p.2/w))) := by
    rw [ContinuousLinearMap.sub_apply,map_sub,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₄.trans (mul_le_mul_of_nonneg_left h₂
      (by positivity))) ((h₃ (F p.2)).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))))
  rw [paperHeatEntry,legEntry_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg y.positive.le _),show y.S^3=(w^2)^3 by rw [ht]]
  refine (mul_le_mul_of_nonneg_left ((inner_weight ψ _ _).trans (mul_le_mul h₁ he
    (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ (w^2)^3)).trans_eq ?_
  field_simp
  ring

end MatrixSmoothing

variable {σ : ℝ}
theorem paper_common_heat_tail (P : ProbabilityMeasure Ω) (hβ : 0 < β)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ M in atTop,
      ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
        {a : Course (Space Ω) m} {i : ℕ} {x : Trajectory.Body}
        {B J t : ℝ} {y : Contact (Space Ω) β},
        StripChoice W φ m B M x a → Trajectory.Body.Safe β J M x →
        Face a t i → Solution a i t y → t ≤ -β*M →
        ∀ (w : Space Ω) (p : UnitTorus × UnitTorus) (u : ℝ),
          u*Real.exp t ≤ dist p.1 p.2 →
          ‖paperHeatEntry y hσ hσ' w p‖ ≤ C*Real.exp (-γ*u) := by
  obtain ⟨D,γ,hD,hγ,h₁⟩ := MatrixSmoothing.kernel_decay (Ω := Ω) hβ hσ hσ'
  refine ⟨D,γ,hD,hγ,?_⟩
  filter_upwards [Spatial.face_large hβ,eventually_ge_atTop (0:ℝ)] with M hs hM
  intro W φ q m a i x B J t y h hx hf hy ht w p u hu
  obtain ⟨G,hG,ha,he,hv⟩ := h.prepared hx hf hy
  have hw := Real.exp_pos t
  have hsmall := hs.shrink hw (show Real.exp t ≤ 2*Real.exp (-β*(M/2)) by
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left
      (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
    linarith only [mul_nonneg hβ.le hM,ht])
  exact (h₁ hw hsmall.unit hsmall.pi hG y w ha he (hv w) p).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      ((le_div_iff₀ hw).mpr hu) (neg_nonpos.mpr hγ.le))) hD)

#print axioms paper_common_heat_tail
end Critical.Shield.Reset
