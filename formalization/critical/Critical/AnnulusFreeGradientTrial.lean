import Critical.AnnulusFreeGradientSplit
import Critical.AnnulusFreeGradientRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "r₀" => Real.sqrt (s.grid.t (i+1))

open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

open Tangent.Cylindrical Tangent.Cylindrical.Channel Tangent.Cylindrical.Local Metric
variable {n : ℕ} {R L : ℝ}

variable {G : ℝ}

/-- Only the differences on a single neighbourhood are needed. -/
def gradientNearby (h : s.Room w) (n k : ℕ) (z z' : ℕ → Ω) (d : Directions n) (x : UnitTorus) (G R : ℝ) :=
  ∀ i < k, Spatial.Gate.restricted (closedBall x R)
    (h.incidence (coord n) i z d - h.incidence (coord n) i z' d) ≤ G * s.grid.t (i+1) * ‖d‖

variable {ε : ℝ}

theorem close_energy (hj : k ≤ s.grid.k) (hr : 0 < r) (hk : 0 < κ)
    (hε : Real.exp (-κ*(R/r)) ≤ ε)
    (hz : h.EnergyBound (coord n) k G z) (hz' : h.EnergyBound (coord n) k G z')
    {d : Directions n} {x : UnitTorus} (hd : h.gradientNearby n k z z' d x (ε*G) R)
    (i : ℕ) (hi : i < k) :
    q.setup.M / s.grid.t (i+1) * weightedEnergy κ r x
      (h.incidence (coord n) i z d - h.incidence (coord n) i z' d) ≤
      q.setup.M * G * (3*ε * ‖d‖) := by
  have ht := s.grid.pos (i+1)
  have he := (Real.exp_pos _).le.trans hε
  refine (mul_le_mul_of_nonneg_left ((bill_pair hk.le hr x _ _ R).trans
    (add_le_add (hd i hi) (mul_le_mul hε
      (add_le_add (h.normalized_energy (coord n) hj hz d i hi)
        (h.normalized_energy (coord n) hj hz' d i hi))
      (add_nonneg (Spatial.Gate.energy_nn _) (Spatial.Gate.energy_nn _)) he)))
    (div_nonneg q.setup.nonneg ht.le)).trans_eq ?_
  field_simp
  ring

def plainPrice (s : Setup β) (hk : 0 < κ) (r C T U g G : ℝ) :=
  packageCost s hk r C T U |g| (s.M * G)

theorem normalized_fee (hj : k ≤ s.grid.k) (hr : 0 < r)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hG : 0 ≤ G) (hz : h.EnergyBound (coord n) k G z)
    (d : Directions n) (x : UnitTorus) :
    h.weighted_fee (coord n) k z d κ r x U (sparsePrice s k hk r b C T) ≤
      plainPrice q.setup hk r C T U w.2.1.2.1 G * ‖d‖ := by
  refine (h.fee_direct (coord n) d U _ hk.le hr x).trans ?_
  exact package_fee hj hr hb hb' hc ht' hk (mul_nonneg q.setup.nonneg hG)
    (norm_nonneg d) _ (mul_le_mul_of_nonneg_left
      (((coord n 0).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (coord_le _ _)))
      (abs_nonneg _)) (h.layer_energy (coord n) hj hz d)

theorem comparison_fee (hj : k ≤ s.grid.k) (hr : 0 < r)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hG : 0 ≤ G) (hε : Real.exp (-κ*(R/r)) ≤ ε)
    (hz : h.EnergyBound (coord n) k G z) (hz' : h.EnergyBound (coord n) k G z')
    {d : Directions n} {x : UnitTorus} (hd : h.gradientNearby n k z z' d x (ε*G) R)
    (U : ℝ) :
    gateSum s k (fun i => h.incidence (coord n) i z d - h.incidence (coord n) i z' d)
      κ r x (sparsePrice s k hk r b C T) ≤
      plainPrice q.setup hk r C T U w.2.1.2.1 G * (3*ε*‖d‖) := by
  have he := (Real.exp_pos _).le.trans hε
  have h₀ : (0:ℝ) ≤ |w.2.1.2.1| * (3*ε*‖d‖) := by positivity
  have hp := package_fee (U:=U) (T:=T) hj hr hb hb' hc ht' hk
    (mul_nonneg q.setup.nonneg hG) (Z:=3*ε*‖d‖) (by positivity) _ h₀
    (h.close_energy hj hr hk hε hz hz' hd)
  rw [zero_mul,zero_add] at hp
  exact hp

end Gauge.Room
end Critical.Shield.Method.Vary
