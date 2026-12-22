import PaperAlignment.PowerConvex
import PaperAlignment.PowerModerateTail
import Critical.AnnulusPowerBudget


noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance evenBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance evenBudgetProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
open Moment
variable (eP : ℕ) {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep
theorem upper_gateEven {D : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    ∀ᶠ M in atTop, gate16 M D (capEven eP) ^ (order eP) ≤ (D*capEven eP)^(eP+2) * M^(-(eP+2:ℝ)+σ/4) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),log_guard16 (show 0 < σ/(4*(eP+2:ℝ)) by positivity)]
    with M hm hl
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hlog := Real.log_nonneg hm
  have hcap := capEven_pos eP
  rw [gate16,show (order eP) = 2*(eP+2) from rfl,pow_mul,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (D*capEven eP*M^(σ/(4*(eP+2:ℝ)))/M)^(eP+2) := by gcongr
    _ = _ := by
      rw [div_pow,mul_pow,← Real.rpow_mul_natCast hM.le,div_eq_mul_inv,mul_assoc,
        ← Real.rpow_natCast M (eP+2),← Real.rpow_neg hM.le,← Real.rpow_add hM]
      congr 2
      push_cast
      field_simp
      ring

theorem budgetEven (hσ : 0 < σ) (hσ' : σ ≤ 1) {G₁ : ℝ} (hG : 0 ≤ G₁)
    {D : ℝ} (hD : 0 < D) (Z ξ : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {b : ℕ}, (b:ℝ) ≤ M^40 →
      Z^(order eP)*Real.exp (ξ/6) *
      (gate16 M D (capEven eP) ^ (order eP)*(2*M^(-σ)*G₁+b*(1/M^(eP+50)))+(2*M^(-capEven eP)*G₁+b*(1/M^(eP+50))))
        ≤ M^(-(eP+2:ℝ)-σ/2) := by
  let C := Z^(order eP)*Real.exp (ξ/6)*(((D*capEven eP)^(eP+2)+1)*(2*G₁+1))
  filter_upwards [eventually_ge_atTop (1:ℝ),upper_gateEven eP hD hσ,
    (tendsto_rpow_atTop (show 0 < σ/4 by positivity)).eventually
      (eventually_ge_atTop C)] with M hm h hC
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hcap := capEven_pos eP
  have hZ := (order_even eP).pow_nonneg Z
  intro b hb
  have hh : (b:ℝ)*(1/M^(eP+50)) ≤ M^(-capEven eP) := by
    rw [Real.rpow_neg hM.le,show capEven eP = ((eP+10:ℕ):ℝ) by simp [capEven],Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/M^(eP+50))).trans_eq (by rw [show M^(eP+50)=M^(eP+10)*M^40 from pow_add M (eP+10) 40];field_simp;ring)
  have hs := hh.trans (Real.rpow_le_rpow_of_exponent_le hm (show -capEven eP ≤ -σ by unfold capEven; linarith only [hσ',Nat.cast_nonneg (α:=ℝ) eP]))
  have hd : M^(-capEven eP) ≤ M^(-(eP+2:ℝ)-3*σ/4) :=
    Real.rpow_le_rpow_of_exponent_le hm (by unfold capEven; linarith)
  have hw : M^(-(eP+2:ℝ)+σ/4)*M^(-σ) = M^(-(eP+2:ℝ)-3*σ/4) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  calc
    _ ≤ Z^(order eP)*Real.exp (ξ/6) *
      ((D*capEven eP)^(eP+2) * M^(-(eP+2:ℝ)+σ/4)*(2*M^(-σ)*G₁+M^(-σ))+
        (2*M^(-(eP+2:ℝ)-3*σ/4)*G₁+M^(-(eP+2:ℝ)-3*σ/4))) := by
      have := hh.trans hd
      gcongr
    _ = C * M^(-(eP+2:ℝ)-3*σ/4) := by unfold C; rw [← hw]; ring
    _ ≤ M^(σ/4) * M^(-(eP+2:ℝ)-3*σ/4) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = M^(-(eP+2:ℝ)-σ/2) := by rw [← Real.rpow_add hM]; congr 1; ring

end Critical.Shield.Spatial.Quartic


