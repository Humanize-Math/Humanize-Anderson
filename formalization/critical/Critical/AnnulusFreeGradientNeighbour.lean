import Critical.AnnulusFreeGradientTrial
import Critical.AnnulusFreeGradientDifference

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientNeighbourFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {ε Y : ℝ} {p : UnitTorus × UnitTorus}

theorem heated_neighbour (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2)
    (hb : 1 ≤ b) (hb' : (k : ℝ) ≤ b) (hc : 0 ≤ C) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hk : 0 < κ) (hG : 0 ≤ G) (hε : Real.exp (-κ*(R/r)) ≤ ε)
    (hz : h.EnergyBound (coord n) k G z) (hz' : h.EnergyBound (coord n) k G z')
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hcol : ∀ x, HeatedColumn s k (column a z ht x) x κ r U T)
    (hcol' : ∀ x, HeatedColumn s k (column a z' ht x) x κ r U T)
    (hchange : ∀ x ∈ ({p.1,p.2} : Set UnitTorus), HeatedColumn s k
      (((ε⁻¹:ℝ):ℂ) • (column a z ht x - column a z' ht x)) x κ r U T)
    {d : Directions n} (hd : h.gradientNearby n k z z' d p.2 (ε*G) R)
    (hP : (a.base^2)⁻¹ * (5*ε * plainPrice q.setup hk r C T U w.2.1.2.1 G) ≤ Y) :
    Nonempty (h.PairCosts (coord n) k z z' a ht κ r (Y*‖d‖) d p) := by
  have he := (Real.exp_pos _).trans_le hε
  refine ⟨⟨U,sparsePrice s k hk r b C T,ε,he,
    h.charged_column hj hr hu hb hc ha ha' hk (hcol' p.2),
    h.charged_column hj hr hu hb hc ha ha' hk (hcol p.1),
    h.charged_column hj hr hu hb hc ha ha' hk (hchange p.2 (by simp)),
    h.charged_column hj hr hu hb hc ha ha' hk (hchange p.1 (by simp)),?_⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  rw [mul_assoc (a.base^2)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ := h.normalized_fee (T:=T) (U:=U) hj hr hb hb' hc ht' hk hG hz d p.2
  have h₂ := h.normalized_fee (T:=T) (U:=U) hj hr hb hb' hc ht' hk hG hz' d p.2
  have h₃ := h.comparison_fee (T:=T) hj hr hb hb' hc ht' hk hG hε hz hz' hd U
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ he.le)
    (mul_le_mul_of_nonneg_left h₂ he.le)) h₃).trans_eq ?_
  ring

end Gauge.Room
end Critical.Shield.Method.Vary
