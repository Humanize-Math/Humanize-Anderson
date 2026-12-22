import Critical.AnnulusFreeGradientLedger
import Critical.AnnulusFreeGradientSeed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {n : ℕ} [NeZero n] {R L : ℝ}

variable {G : ℝ}

/-- Spatially weighted energy of each inserted amplitude for inputs in one ball.
The unweighted estimate uses the original energy bound. -/
def beamLedger (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (κ r G L : ℝ) :=
  ∀ c : UnitTorus, ∀ d : Directions n, ‖d‖ ≤ 1 → ∀ i < k,
    weightedEnergy (-(4*κ)) r c (h.incidence (coord n) i z (beams n c (L/2) d)) ≤
      G * s.grid.t (i+1) * Real.exp (2*κ*(L/r))

omit [NeZero n] in
theorem beam_energy (hk : k ≤ s.grid.k) (ha : h.beamLedger n k z κ r G L)
    (x : UnitTorus) (d : Directions n) (i : ℕ) (hi : i < k) :
    weightedEnergy (-(4*κ)) r x (h.incidence (coord n) i z (beams n x (L/2) d)) ≤
      (G * s.grid.t (i+1) * Real.exp (2*κ*(L/r))) * ‖d‖ := by
  let v := ‖d‖⁻¹ • d
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases hd : d = 0
    · simp [hd]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have he : ‖d‖ • v = d := by
    by_cases hd : d = 0
    · simp [hd,v]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hd) d
  have hscale (c : ℝ) (Q : C(UnitTorus,ℝ)) :
      weightedEnergy (-(4*κ)) r x (c • Q) = |c| * weightedEnergy (-(4*κ)) r x Q := by
    let T : C(UnitTorus,ℝ) := ⟨fun y =>
      Real.exp (-(-(4*κ))*(dist y x/r)) * Q y, by fun_prop⟩
    refine Eq.trans ?_ (scale_energy c T)
    unfold weightedEnergy
    congr 1
    ext y
    simp only [ContinuousMap.coe_mk,ContinuousMap.smul_apply,T,smul_eq_mul]
    ring
  calc
    _ = weightedEnergy (-(4*κ)) r x
        (‖d‖ • h.incidence (coord n) i z (beams n x (L/2) v)) := by
      rw [← h.incidence_scale (coord n) (hi.trans_le hk),← map_smul,he]
    _ ≤ _ := by
      rw [hscale,abs_of_nonneg (norm_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right (ha x v hv i hi) (norm_nonneg _)

theorem package_ready (hj : k ≤ s.grid.k) (hk : 0 < κ) (hr : 0 < r)
    (hε : h.data.i.ε * φ.radius ≤ r) (hG : 0 ≤ G)
    (ha : h.EnergyBound (coord n) k G z) (hl : h.beamLedger n k z κ r G L) :
    h.PerturbationBounds (coord n) k z κ r (Real.exp (4*κ)*|w.2.1.2.1|)
      (q.setup.M*G) (fun c d => beams n c (L/2) d) L := by
  refine ⟨fun d => ?_,fun d i hi => h.layer_energy (coord n) hj ha d i hi,?_⟩
  · have hh := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 4*κ)
    exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _) hh)
      (((coord n 0).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (coord_le _ _)))
      (norm_nonneg _) (by positivity)
  intro c e he d
  refine ⟨h.projected_seed L hk hr hε c e he d,?_⟩
  intro i hi
  have ht := s.grid.pos (i+1)
  have hc : Real.exp (2*κ*(L/r)) ≤ Real.exp (2*κ*(dist c e/r)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right he.le hr.le) (by positivity))
  refine (mul_le_mul_of_nonneg_left ((h.beam_energy hj hl c d i hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (norm_nonneg _)))
    (div_nonneg q.setup.nonneg ht.le)).trans_eq ?_
  field_simp
  ring

end Gauge.Room
end Critical.Shield.Method.Vary
