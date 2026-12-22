import PaperAlignment.CommonRecenter

/-! The two measurements use the same test vectors in physical coordinates. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterDecayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem changed_decay (hβ : 0 < β) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β)
        (ω : Space Ω) (v : Reference y), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w heatCost → ∀ p : UnitTorus × UnitTorus,
          ‖paperHeatEntry v.changed hσ hσ' ω p‖ ≤ C*Real.exp (-γ*(dist p.1 p.2/w)) := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := leg_rows (Ω := Ω) (β := β) hσ hσ'
  obtain ⟨κ,hk,hl,hr,hg⟩ := Reference.weighted_measurement_green (Ω := Space Ω) hβ
    (by unfold heatCost; positivity : 0 ≤ heatCost) hγ
  refine ⟨C^2*Real.exp κ*(4/β+2),2*κ/3,by positivity,by positivity,?_⟩
  intro w hw hu hp G hG y ω v ha ht hv p
  let ψ := radial p.1 w κ
  let F := leg y.a hσ hσ' y.positive
  obtain ⟨h₁,h₂,h₃⟩ := hc hw hu hp hk hl hr hG y ha ht p.1 p.2
  have h₄ := hg hw hu hp hG y ω v ha ht hv p.1 (F p.2)
  have he : ‖Decay.weight ψ ((v.R ω - y.a.shortGreen y.s) (F p.2))‖ ≤
      (4/β*w^2+2*w^2)*(C/w^4 * Real.exp (-(2*κ/3)*(dist p.1 p.2/w))) := by
    rw [ContinuousLinearMap.sub_apply,map_sub,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₄.trans (mul_le_mul_of_nonneg_left h₂
      (by positivity))) ((h₃ (F p.2)).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))))
  rw [paperHeatEntry,legEntry_eq,v.changed_G]
  change ‖((y.S^3:ℝ):ℂ)*⟪F p.1,(v.R ω-y.a.shortGreen y.s) (F p.2)⟫_ℂ‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg y.positive.le _),show y.S^3=(w^2)^3 by rw [ht]]
  refine (mul_le_mul_of_nonneg_left ((inner_weight ψ _ _).trans (mul_le_mul h₁ he
    (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ (w^2)^3)).trans_eq ?_
  field_simp
  ring

end MatrixSmoothing

namespace Reference
open MatrixSmoothing
variable {σ ε : ℝ} (p v : Reference y)

theorem entry_near (hσ : 0 < σ) (hu : σ ≤ 1) (hs : y.S ≤ 1)
    (he : 0 ≤ ε) (hd : ∀ i j, |p.G i j - v.G i j| ≤ ε) (w : Space Ω)
    (u : UnitTorus × UnitTorus) :
    ‖paperHeatEntry p.changed hσ hu w u - paperHeatEntry v.changed hσ hu w u‖ ≤
      (512*(heatConstant σ/β)^2)*ε := by
  let f := leg y.a hσ hu y.positive
  have hh := leg_bound y.a hσ hu y.positive hs
  have hy := y.positive
  have hβ := y.pos
  rw [p.changed_difference v,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ y.S^3)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul (hh u.1)
    (((p.R w - v.R w).le_opNorm _).trans (mul_le_mul (p.inverse_norm v he hd w) (hh u.2)
      (norm_nonneg _) (by positivity))) (norm_nonneg _)
      ((norm_nonneg _).trans (hh u.1)))) (by positivity : 0 ≤ y.S^3)).trans_eq ?_
  field_simp
  ring

theorem interpolate {γ X D d : ℝ} (he : 0 ≤ ε) (hn : 0 ≤ X) (hD : 0 ≤ D)
    (ha : X ≤ D*ε) (hb : X ≤ C*Real.exp (-γ*d)) (hC : 0 ≤ C) :
    X ≤ Real.sqrt (D*C)*Real.sqrt ε*Real.exp (-(γ/2)*d) := by
  apply (sq_le_sq₀ hn (by positivity)).mp
  have h₀ := mul_le_mul ha hb hn (mul_nonneg hD he)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hD hC),Real.sq_sqrt he,
    sq (Real.exp _),← Real.exp_add,show -(γ/2)*d + -(γ/2)*d = -γ*d by ring,sq]
  exact h₀.trans_eq (by ring)

end Reference
end Critical.Shield.Reset
