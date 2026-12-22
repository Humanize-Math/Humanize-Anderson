import Critical.ClockProfileStrip
import Critical.ClockProfileFullTrim

/-! The initial kinetic trace needs the mixed estimate only on the four coordinate axes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileSingleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Return.Difference
variable {G : KineticMatrix}

theorem point_trace {Y : Type} [MeasurableSpace Y] {μ : ProbabilityMeasure Y}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (μ : Measure Y))
    (i : Cutoff) (b : Contact Y β) {g H C : ℝ} (h : matrixCube G (1/8))
    (ha : b.a = matrixHeat G h) (hh : 0 ≤ H) (hv : ∀ z, ‖b.b.V z‖ ≤ H)
    (hf : Summable (TwoLoop.Return.covariance φ i.ε))
    (hp : Difference.Probes φ i.ε b.S G N δ C) (hC : C*N^(-δ) ≤ 1)
    (hg : g^2 ≤ 64/N)
    (hc : ∀ j, |cosine μ (probeValue (remainder φ W i b g c)) j j| ≤ g^2) :
    |(measuredMatrix μ (probeValue b.field)).trace| ≤ 512/N := by
  let Z := measuredMatrix μ (probeValue b.field)
  let V := Difference.tensor φ i.ε b.S G
  have he (j : Fin 4) : |Z j j - g^2*V j j| ≤ g^2 := by
    have hh' := error_cosine φ W i b h ha hh hv g c j j
    rw [cosine_value φ W i h b.positive hf] at hh'
    simp only [Z,measuredMatrix,V,Difference.tensor,Matrix.of_apply,Critical.Coordinates.extract,
      if_true,hh']
    exact hc j
  have h₀ : |Z.trace-g^2*V.trace| ≤ 4*g^2 := by
    simp only [Matrix.trace,Matrix.diag_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _ => he j)).trans_eq (by simp))
  have h₁ : |V.trace| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hp.tensor_trace,hC,d₀_range.1,d₀_range.2,
      show V.trace = (Difference.tensor φ i.ε b.S G).trace by rfl]
  have h₂ : |g^2*V.trace| ≤ g^2*2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  change |Z.trace| ≤ _
  rw [abs_le]
  simp only [div_eq_mul_inv] at hg ⊢
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₂,hg,sq_nonneg g]

end Gauge
end Critical.Shield.Method.Vary
