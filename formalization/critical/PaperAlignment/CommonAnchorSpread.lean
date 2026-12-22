import PaperAlignment.CommonAnchorLimit

/-! Spatial decay at a fixed width in the chosen measurement metric. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance commonAnchorSpreadUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonAnchorSpreadProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000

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


theorem anchor_far (hβ : 0 < β) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ {w}, Small w →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β)
        (ω : Space Ω) (v : Reference y), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w Method.heatCost →
      ∀ {τ n} (ht : 0 < τ) (hn : 0 < n), τ/n^2 ≤ 1 → τ ≤ w^2 →
      ∀ x, ∀ᵐ u ∂ν, ‖Sync.heat ht hn (anchorField v hσ hu x ω) u‖ ≤
        D*n^2*(w^2/τ)*Real.exp (-c*(dist x u/w)) := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := anchor_rows (Ω := Ω) (β := β) hσ hu
  obtain ⟨κ,hk,hl,hr,hg⟩ := Reference.weighted_measurement_green (Ω := Space Ω) hβ
    (by unfold Method.heatCost; positivity : 0 ≤ Method.heatCost) hγ
  let L := 4/β*(C*Real.exp κ)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨2*κ/3,smoothing*Real.exp (2*κ/3)*L,by positivity,
    mul_nonneg (mul_nonneg smoothing_nn (Real.exp_pos _).le) hL,?_⟩
  intro w hw G hG y ω v ha hs hp τ n hτ hn hσ' hi x
  apply blurred_far hw hk hτ hn hσ' hi (anchorField v hσ hu x ω) x
  have h₁ := (hc hw.pos hw.unit hw.pi hk hl hr v.cube y v rfl hs x x).1
  have h₂ := Contact.dual_estimate (show 0 ≤ 4/β*w^2 by positivity)
    (v.heat.sym_screen y.s y.b v.R v.inverse ω) (hg hw.pos hw.unit hw.pi hG y ω v ha hs hp x)
    (legSource v.heat hσ hu y.positive x)
  have h₃ : ‖Decay.weight (-radial x w κ) (legSource v.heat hσ hu y.positive x)‖ ≤
      C * Real.exp κ := by
    rw [legSource,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
      show y.S^2 = (w^2)^2 by rw [hs]]
    have hw' := hw.pos
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by field_simp; ring)
  refine h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4/β*w^2)).trans_eq ?_)
  unfold L
  ring

end Critical.Shield.Spatial
