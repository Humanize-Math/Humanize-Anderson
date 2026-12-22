import Critical.AnnulusPowerPrice

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moderatePriceBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderatePriceBudgetProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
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

def gate16 (M D σ : ℝ) := Real.sqrt (D*σ*Real.log M/M)

theorem log_guard16 {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ M : ℝ in atTop, Real.log M ≤ M^ρ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (isLittleO_log_rpow_atTop hρ).tendsto_div_nhds_zero.eventually
      (gt_mem_nhds zero_lt_one)] with M hm hx
  exact ((div_lt_one (by positivity : 0 < M^ρ)).mp hx).le

theorem upper_gate16 {D : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    ∀ᶠ M in atTop, gate16 M D 10 ^ 16 ≤ (D*10)^8 * M^(-8+σ/4) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),log_guard16 (show 0 < σ/32 by positivity)]
    with M hm hl
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have hlog := Real.log_nonneg hm
  rw [gate16,show 16 = 2*8 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (D*10*M^(σ/32)/M)^8 := by gcongr
    _ = _ := by
      rw [div_pow,mul_pow,← Real.rpow_mul_natCast hM.le,div_eq_mul_inv,mul_assoc,
        ← Real.rpow_natCast M 8,← Real.rpow_neg hM.le,← Real.rpow_add hM]
      congr 2
      push_cast
      ring

theorem budget16 (hσ : 0 < σ) (hσ' : σ ≤ 1) {G₁ : ℝ} (hG : 0 ≤ G₁)
    {D : ℝ} (hD : 0 < D) (Z ξ : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {b : ℕ}, (b:ℝ) ≤ M^40 →
      Z^16*Real.exp (ξ/6) *
      (gate16 M D 10 ^ 16*(2*M^(-σ)*G₁+b*(1/M^50))+(2*M^(-(10:ℝ))*G₁+b*(1/M^50)))
        ≤ M^(-8-σ/2) := by
  let C := Z^16*Real.exp (ξ/6)*(((D*10)^8+1)*(2*G₁+1))
  filter_upwards [eventually_ge_atTop (1:ℝ),upper_gate16 hD hσ,
    (tendsto_rpow_atTop (show 0 < σ/4 by positivity)).eventually
      (eventually_ge_atTop C)] with M hm h hC
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hm
  intro b hb
  have hh : (b:ℝ)*(1/M^50) ≤ M^(-(10:ℝ)) := by
    rw [Real.rpow_neg hM.le,show M^(10:ℝ) = M^(10:ℕ) by exact_mod_cast Real.rpow_natCast M 10]
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/M^50)).trans_eq (by field_simp; ring)
  have hs := hh.trans (Real.rpow_le_rpow_of_exponent_le hm (show -(10:ℝ) ≤ -σ by linarith))
  have hd : M^(-(10:ℝ)) ≤ M^(-8-3*σ/4) :=
    Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  have hw : M^(-8+σ/4)*M^(-σ) = M^(-8-3*σ/4) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  calc
    _ ≤ Z^16*Real.exp (ξ/6) *
      ((D*10)^8 * M^(-8+σ/4)*(2*M^(-σ)*G₁+M^(-σ))+
        (2*M^(-8-3*σ/4)*G₁+M^(-8-3*σ/4))) := by
      have := hh.trans hd
      gcongr
    _ = C * M^(-8-3*σ/4) := by unfold C; rw [← hw]; ring
    _ ≤ M^(σ/4) * M^(-8-3*σ/4) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = M^(-8-σ/2) := by rw [← Real.rpow_add hM]; congr 1; ring

end Critical.Shield.Spatial.Quartic
