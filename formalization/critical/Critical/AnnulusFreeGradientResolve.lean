import Critical.AnnulusFreeGradientResolved

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradResolveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Tangent.Cylindrical.Channel Tangent.Cylindrical.Local Metric
variable {n : ℕ} {h} {G ε : ℝ} {hk : 0 < κ}
local notation "active₀" => Sparse (fun i => h.frozenMask i z) (diameterAt s) k J (rangeFactor s) q₀
local notation "bill₀" => 2 * scaleGain q (linkGain hk C) J

theorem LinkBudget.energy (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hs : active₀) (hz : h.Resolved n k z)
    (hl : h.ActiveLinks k z z κ C ρ) (hg : |w.2.1.2.1| ≤ 8)
    (hI : 0 ≤ I) (hG : (bill₀)*I ≤ G)
    (hu : ∀ d : Directions n, ‖d‖ ≤ 1 → ∀ i < k,
      Spatial.Gate.energy (h.incoming (coord n) z d i) ≤ I*s.grid.t (i+1)) :
    h.EnergyBound (coord n) k G z := by
  intro d hd
  refine ⟨?_,?_,(hz d).2⟩
  · have hh := ((coord n 0).le_opNorm d).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (coord_le _ _)).trans hd)
    exact (h.seedSheet_energy (coord n) d).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hh).trans hg)
  have he : |(0 : ℝ)| * Real.sqrt (s.grid.t k) ≤ κ * 1 := by rw [abs_zero,zero_mul]; positivity
  have hh (i : ℕ) (hi : i < k) :
      weightedEnergy 0 1 0 (h.incoming (coord n) z d i) ≤ I * s.grid.t (i+1) := by
    rw [← tilt_energy,zero_tilt]
    exact hu d hd i hi
  intro i hi
  have ht' := p.control ht zero_lt_one he hs 0 (hz d).1
    (fun j hj i hi => hl.one j hj i hi d) hI hh i hi
  rw [← tilt_energy,zero_tilt] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_right hG (s.grid.pos _).le)

theorem LinkBudget.beam (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hs : active₀) (hz : h.Resolved n k z)
    (hl : h.ActiveLinks k z z κ C ρ)
    (hr : 0 < r) (ha : |4*a| * Real.sqrt (s.grid.t k) ≤ κ*r)
    (hI : 0 ≤ I) (hG : (bill₀)*I ≤ G)
    (hu : ∀ c : UnitTorus, ∀ d : Directions n, ‖d‖ ≤ 1 → ∀ i < k,
      weightedEnergy (-(4*a)) r c (h.incoming (coord n) z (beams n c (L/2) d) i) ≤
        I*s.grid.t (i+1)*Real.exp (2*a*(L/r))) :
    h.beamLedger n k z a r G L := by
  intro c d hd i hi
  let v := beams n c (L/2) d
  let f := Real.exp (2*a*(L/r))
  have hf : 0 < f := Real.exp_pos _
  have hx : |-(4*a)| * Real.sqrt (s.grid.t k) ≤ κ*r := by rwa [abs_neg]
  have hu' (i : ℕ) (hi : i < k) :
      weightedEnergy (-(4*a)) r c (h.incoming (coord n) z v i) ≤ I*f*s.grid.t (i+1) :=
    (hu c d hd i hi).trans_eq (mul_right_comm _ _ _)
  have ht' := p.control ht hr hx hs c (hz v).1
    (fun j hj i hi => hl.one j hj i hi v) (mul_nonneg hI hf.le) hu' i hi
  refine ht'.trans ?_
  rw [← mul_assoc,mul_right_comm _ f]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG (s.grid.pos _).le) hf.le

theorem LinkBudget.nearby (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hs : active₀) (hz : h.Resolved n k z) (hz' : h.Resolved n k z')
    (hl : h.ActiveLinks k z z' κ C ρ) (hr : 0 < r)
    (ha : |4*a| * Real.sqrt (s.grid.t k) ≤ κ*r) (h₀ : 0 ≤ a)
    (hI : 0 ≤ I) (hG : (bill₀)*I ≤ G)
    (he : Real.exp (-a*(R/r)) ≤ ε) (x : UnitTorus) (d : Directions n)
    (hu : ∀ i < k, weightedEnergy (4*a) r x (h.movedInput n z z' d i) ≤
        (I*‖d‖*Real.exp (-(5*a)*(R/r)))*s.grid.t (i+1)) :
    h.gradientNearby n k z z' d x (ε*G) R := by
  intro i hi
  let Q : ℕ → C(UnitTorus,ℝ) :=
    fun l => h.incidence (coord n) l z d - h.incidence (coord n) l z' d
  have ht' := p.control (Q:=Q) ht hr ha hs x (hz.difference hz' ht d)
    (fun j hj i hi => hl.both j hj i hi d) (by positivity) hu i hi
  have hL : 0 ≤ bill₀ := by
    unfold scaleGain
    have := scaleBound_pos q
    have := linkGain_nn hk p.cost
    positivity
  refine (restricted_tilt (by positivity : 0 ≤ 4*a) hr x R (Q i)).trans ?_
  rw [tilt_energy]
  refine (mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le).trans ?_
  have h₁ : Real.exp (4*a*(R/r))*Real.exp (-(5*a)*(R/r)) ≤ ε := by
    rw [← Real.exp_add,show 4*a*(R/r) + -(5*a)*(R/r) = -a*(R/r) by ring]
    exact he
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul h₁ hG (mul_nonneg hL hI)
    ((Real.exp_pos _).le.trans he)) (mul_nonneg (s.grid.pos (i+1)).le (norm_nonneg d))
  convert h₂ using 1 <;> ring

end Room
end Gauge
end Critical.Shield.Method.Vary
