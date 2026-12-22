import PaperAlignment.WaveMixedWeights

/-! The mixed inverse pairing decays uniformly with the distance between its
two physical positions. No expectation is used. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveMixedDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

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

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

variable {H c : ℝ}


variable {w κ : ℝ} {F : UnitTorus → UnitTorusL2}

theorem mixed_decay_rows (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ) (_hg : 0 < γ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hF : LocalRows F w C γ)
    {U : UnitTorusOperator} (hU : ‖U‖ ≤ M)
    (h : ∀ x u, ‖Decay.weight (Decay.radial x w κ) (U u)‖ ≤ M * ‖Decay.weight (Decay.radial x w κ) u‖)
    (x z : UnitTorus) :
    ‖⟪F x,U (F z)⟫_ℂ‖ ≤ M*(C/w^4)^2*(2+Real.exp κ)*
      Real.exp (-(min κ γ/32)*(dist x z/w)) := by
  let R := dist x z/w/32
  have hr : 0 ≤ R := by unfold R; positivity
  let E := Real.exp (-(min κ γ/32)*(dist x z/w))
  have he {t : ℝ} (ht : min κ γ ≤ t) : Real.exp (-(t*R)) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    exact (neg_le_neg (mul_le_mul_of_nonneg_right ht hr)).trans_eq (by unfold R; ring)
  obtain ⟨f,hf,hf₀,hf'⟩ := hF.close x R
  obtain ⟨g,hg₀,hg₁,hg'⟩ := hF.close z R
  have h₁ := (mixed_pair hw hu hk hM rfl hf hg₀ (h x)).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (he (min_le_left κ γ)) (by positivity))
      (hf₀.trans (hF.bound x)) (norm_nonneg _) (by unfold E; positivity))
      (hg₁.trans (hF.bound z)) (norm_nonneg _) (by unfold E; positivity))
  have h₂ := (norm_inner_le_norm (𝕜:=ℂ) (F x-f) (U (F z))).trans
    (mul_le_mul (hf'.trans (mul_le_mul_of_nonneg_left (he (min_le_right κ γ)) (by positivity)))
      ((U.le_opNorm _).trans (mul_le_mul hU (hF.bound z) (norm_nonneg _) hM))
      (norm_nonneg _) (by unfold E; positivity))
  have h₃ := (norm_inner_le_norm (𝕜:=ℂ) f (U (F z-g))).trans
    (mul_le_mul (hf₀.trans (hF.bound x)) ((U.le_opNorm _).trans
      (mul_le_mul hU (hg'.trans (mul_le_mul_of_nonneg_left (he (min_le_right κ γ)) (by positivity)))
        (norm_nonneg _) hM)) (norm_nonneg _) (by positivity))
  have hi : ⟪F x,U (F z)⟫_ℂ = ⟪F x-f,U (F z)⟫_ℂ + ⟪f,U (F z-g)⟫_ℂ + ⟪f,U g⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]; abel
  rw [hi]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₂ h₃)) h₁).trans_eq ?_)
  unfold E
  ring

theorem mixed_decay (hβ : 0 < β) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β)
        (ω : Space Ω) (v : Reference y), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w heatCost → ∀ p : UnitTorus × UnitTorus,
          ‖mixedRead v ω p‖ ≤ C*Real.exp (-γ*(dist p.1 p.2/w)) := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := mixed_rows (Ξ:=Space Ω) β
  obtain ⟨κ,hk,_,_,hg⟩ := Reference.weighted_measurement_green (Ω := Space Ω) hβ
    (by unfold heatCost; positivity : 0 ≤ heatCost) hγ
  refine ⟨4/β*C^2*(2+Real.exp κ),min κ γ/32,by positivity,by positivity,?_⟩
  intro w hw hu hp G hG y ω v ha ht hv p
  have hh : ‖v.R ω‖ ≤ 4/β*w^2 := by
    refine (v.bound ω).trans ?_
    rw [ht]
    field_simp
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg w]) hβ.le
  have hj := mixed_decay_rows hw hu hk hγ hC (by positivity : 0 ≤ 4/β*w^2)
    (hc hw hu hp hG y v ha ht) hh (hg hw hu hp hG y ω v ha ht hv) p.1 p.2
  rw [mixedRead,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg y.positive.le _),ht]
  exact (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (w^2)^3)).trans_eq
    (by field_simp; ring)

end Comparison
end Critical.Shield.Reset
