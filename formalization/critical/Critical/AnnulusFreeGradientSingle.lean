import Critical.AnnulusFreeGradientSensorColumns
import Critical.AnnulusFreeGradientInterpolation
import Critical.AnnulusFreeGradientDegree
import Critical.AnnulusFreeGradientColumnStep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance physicalColumnsSingleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


open Shot

variable {θ : ℝ} {n : ℕ}

def inputPower (θ : ℝ) (n : ℕ) := gradientPower θ n/4

theorem inputPower_pos (ht : 0 < θ) (n : ℕ) : 0 < inputPower θ n := by
  unfold inputPower gradientPower
  positivity

theorem input_allowance (ht : 0 < θ) (hu : θ ≤ 1) (n : ℕ) (C : ℝ) :
    ∀ᶠ N in atTop, let Z := N^(inputPower θ n);
      0 < Z ∧ Z ≤ N ∧ C ≤ N ∧ Z^6*C^2+1 ≤ (probeMoment N θ n)^4 ∧
        Z^6*C^2+1 ≤ (Board.gradientSize N θ)^4 := by
  have hh := inputPower_pos ht n
  have hn := tendsto_rpow_atTop hh
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,
    hn.eventually (eventually_ge_atTop (C^2+1))] with N hN hC hm
  let Z := N^(inputPower θ n)
  have hn' := zero_le_one.trans hN
  have hz : 1 ≤ Z := Real.one_le_rpow hN hh.le
  have hp : 1 ≤ (↑(n+3:ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n+3 by omega)
  have h₀ : gradientPower θ n ≤ θ/8/512 :=
    div_le_self (by positivity) hp
  have h : (probeMoment N θ n)^4 = Z^16 := by
    unfold probeMoment Z inputPower
    rw [← Real.rpow_mul_natCast hn',← Real.rpow_mul_natCast hn']
    congr 1
    push_cast
    ring
  have h₁ : Z^6*C^2+1 ≤ (probeMoment N θ n)^4 := calc
    _ ≤ Z^6*(C^2+1) := by rw [mul_add,mul_one]; gcongr; exact one_le_pow₀ hz
    _ ≤ Z^6*Z := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = Z^7 := (pow_succ Z 6).symm
    _ ≤ Z^16 := pow_le_pow_right₀ hz (by decide)
    _ = _ := h.symm
  have h₂ : probeMoment N θ n ≤ Board.gradientSize N θ :=
    Real.rpow_le_rpow_of_exponent_le hN h₀
  refine ⟨zero_lt_one.trans_le hz,?_,hC,h₁,h₁.trans
    (pow_le_pow_left₀ (by unfold probeMoment; positivity) h₂ _)⟩
  exact (Real.rpow_le_rpow_of_exponent_le hN
    (show inputPower θ n ≤ 1 by unfold inputPower; linarith)).trans_eq (Real.rpow_one N)

def UnweightedRows (h : s.Room w) (a : Contact (ℕ → Ω) β) (k : ℕ) (r Z : ℝ)
    (z : ℕ → Ω) : Prop :=
  (∀ j, ∀ hj : j < s.grid.k, j < k → ∀ x l,
    let t := Real.sqrt (s.grid.t (j+1))
    ScaledSixteenth (h.selected hj z ((m.probes t).p l x)) x 0 t (Z*t^4)) ∧
  ∀ x, ScaledSixteenth (column a z (show 0 < a.S/16 by linarith only [a.positive]) x) x 0 r Z

def SingleRows (h : s.Room w) (a : Contact (ℕ → Ω) β) (k n : ℕ) (κ r N θ : ℝ)
    (z : ℕ → Ω) : Prop :=
  h.FullMoments k z κ (probeMoment N θ n) ∧
  ∀ x, let p := column a z (show 0 < a.S/16 by linarith only [a.positive]) x;
    ScaledEighth p x (4*κ) r (Board.gradientSize N θ) ∧
    ScaledSixteenth p x 0 r N ∧ ‖weightedColumn (16*κ) r x p‖ ≤ N

theorem ScaledSixteenth.mono (hr : 0 < r) (hz : 0 ≤ Z) (h : ScaledSixteenth u x κ r Z)
    (he : Z ≤ C) : ScaledSixteenth u x κ r C := by
  refine ⟨h.1,h.2.trans ?_⟩
  gcongr

end Gauge.Room
end Critical.Shield.Method.Vary
