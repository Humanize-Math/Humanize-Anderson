import PaperAlignment.CommonIdentify
import PaperAlignment.CommonAdjust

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


theorem leg_rows (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w κ : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      0 < κ → 2*Real.pi*κ ≤ γ/2 → 2*κ/3 ≤ γ/2 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β),
        y.a = matrixHeat G hG → y.S = w^2 → ∀ x z : UnitTorus,
      ‖Decay.weight (-radial x w κ) (leg y.a hσ hσ' y.positive x)‖ ≤ C/w^4 * Real.exp κ ∧
      ‖Decay.weight (radial x w κ) (leg y.a hσ hσ' y.positive z)‖ ≤
        C/w^4 * Real.exp (-(2*κ/3)*(dist x z/w)) ∧
      ∀ u, ‖Decay.weight (radial x w κ) (y.a.shortGreen y.s u)‖ ≤
        2*w^2*‖Decay.weight (radial x w κ) u‖ := by
  obtain ⟨M,γ,hM,hγ,hm⟩ := exponential
  obtain ⟨D,hD,hd⟩ := weighted_row hγ (by positivity : 0 ≤ M/σ^3)
  obtain ⟨η,C,hη,hC,hc⟩ := shift_bound
  obtain ⟨A,hA,hg⟩ := exists_gauge
  let γ' := min γ (η/(A+1))
  refine ⟨Real.exp 1*(C*D),γ',by positivity,by unfold γ'; positivity,?_⟩
  intro w κ hw hu hp hk h₁ h₂ G hG y ha ht x z
  have h₃ : γ'/2 ≤ γ/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  let v := Real.sqrt (σ*w^2)
  have hv : 0 < v := by unfold v; positivity
  have hs : v^2 = σ*w^2 := Real.sq_sqrt (by positivity)
  have hl : v ≤ w := (sq_le_sq₀ hv.le hw.le).mp (by
    rw [hs]; exact mul_le_of_le_one_left (sq_nonneg _) hσ')
  let V := corrVector hG (mul_pos hσ y.positive)
  have hvect (a : UnitTorus) : ∀ᵐ u ∂(volume : Measure UnitTorus),
      ‖V a u‖ ≤ M/σ^3/w^6*Real.exp (-γ*(dist a u/w)) := by
    filter_upwards [corrVector_ae hG (mul_pos hσ y.positive) a] with u hu'
    have hh := hm hG hv (hl.trans hu)
      ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)).trans hp) a u
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left (dist_nonneg : 0 ≤ dist a u) hv hl) (neg_nonpos.mpr hγ.le))
    unfold V
    rw [hu',Complex.norm_conj,ht,← hs]
    refine (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_
    rw [show v^6 = (v^2)^3 by ring,hs]
    ring
  let ψ := radial x w κ
  have hL := hd hw x _ (hvect x) (-ψ) κ (radial_left hw hu hk (h₁.trans h₃) x)
  have hR := hd hw z _ (hvect z) ψ _ (radial_right hw hu hk (h₂.trans h₃) x z)
  have hk' : A*κ/w*w ≤ η := by
    have h₄ : κ ≤ η/(A+1) := (show κ ≤ γ' by linarith only [hk,h₂]).trans (min_le_right _ _)
    have h₅ := (le_div_iff₀ (by positivity)).mp h₄
    rw [div_mul_cancel₀ _ hw.ne']
    linarith only [h₅,hk]
  have hT (u : UnitTorusL2) : ‖Decay.weight ψ (shift y.a y.S (σ*y.S) u)‖ ≤
      C*‖Decay.weight ψ u‖ := by
    rw [ha,ht,←hs]
    exact (hc hG (hg x hw hk.le) hw hu hp hk' hv hl u).1
  have hL' := (dual_estimate hC (shift_sym _ y.positive (mul_pos hσ y.positive)) hT (V x)).trans
    (mul_le_mul_of_nonneg_left hL hC)
  have hR' := (hT (V z)).trans (mul_le_mul_of_nonneg_left hR hC)
  have hσS : Real.exp (σ*y.S) ≤ Real.exp 1 := by
    rw [ht]
    exact Real.exp_le_exp.mpr ((mul_le_of_le_one_left (sq_nonneg _) hσ').trans
      (pow_le_one₀ hw.le hu))
  rw [ha] at hL' hR' ⊢
  rw [leg_row hσ hσ' y.positive hG x,leg_row hσ hσ' y.positive hG z,map_smul,
    map_smul,norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨(mul_le_mul hσS hL' (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring),
    (mul_le_mul hσS hR' (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring),?_⟩
  intro u
  have hfree := (hc hG (hg x hw hk.le) hw hu hp hk' hw le_rfl u).2
  have he : Alarm.Mass.green (matrixHeat G hG) (w^2) = (matrixHeat G hG).shortGreen y.s := by
    rw [←ht,Alarm.Mass.green,Contact.S,time,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
  rw [he] at hfree
  exact hfree

end MatrixSmoothing
end Critical.Shield.Reset
