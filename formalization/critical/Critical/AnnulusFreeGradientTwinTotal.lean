import Critical.AnnulusFreeGradientTwinInitial
import Critical.AnnulusFreeGradientTwinPast
import Critical.AnnulusFreeGradientStablePairCut
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinTotalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator



open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


open Spatial.Fourth Tangent.FreeSum
variable {κ Z c H b D₁ : ℝ} {S : Set UnitTorus}


open Tangent.Cylindrical.Channel Tangent.Cylindrical.Local
variable {n k : ℕ}


variable {I : ℝ}

theorem PairedOn.total (p : h.PairedOn hj z z' S K M C F G L c κ Z H)
    (e : h.ErrorBudget j c F) (hk : 0 < κ) (hz : 0 ≤ Z)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hS : MeasurableSet S)
    (hg : 0 ≤ w.2.1.2.1) (ha : (⌊A⌋₊:ℝ)⁻¹ ≤ 2*w.2.1.2.1)
    (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z') (d : Directions n)
    (hEnergy : h.EnergyBound (coord n) k I z') (hI : I ≤ w.2.1.2.1*N)
    (hN : 0 ≤ N) (hr : r₁ ≤ 1/2) (hb : 1 ≤ b) (hC : 0 ≤ D₁)
    (ht : k ≤ s.grid.k) (hj' : j < k)
    (hthin : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) D₁)
    (hb' : (j:ℝ)*Real.sqrt (1/b) ≤ 1) (hA : (j:ℝ)*Real.exp (-A) ≤ 1)
    (hc : firstPrice G L hk H Z + pastPrice q G L hk D₁ H Z * N ≤ N^2) :
    c*restricted S (h.crossRate n j z z' d-h.incidence (coord n) j z' d) ≤
      w.2.1.2.1*N^2*‖d‖*τ := by
  let Q : ℕ → C(UnitTorus,ℝ) := fun i => h.incidence (coord n) i z' d
  have hh (i : ℕ) (hi : i < j) : Spatial.Gate.energy (Q i) ≤
      (w.2.1.2.1*N*‖d‖)*s.grid.t (i+1) := by
    refine (h.normalized_energy (coord n) ht hEnergy d i (hi.trans hj')).trans ?_
    rw [mul_right_comm (w.2.1.2.1*N)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI
      (s.grid.pos _).le) (norm_nonneg _)
  have he := p.past e hk hr hb hC hz (fun i hi => hthin i (hi.trans_le hj')) hS Q
    (fun i _ y hy => h.incidence_silent (coord n) i z' d y hy) (by positivity) hh hb' hA
  rw [h₁.cross h₂ ht d j hj',(h₂ d).1 j hj',add_sub_add_comm,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (restricted_add S _ _) (zero_le_one.trans p.base)).trans ?_
  rw [mul_add]
  refine (add_le_add (p.initial e hk hz hG hL hS hg ha h₁ h₂ d) he).trans ?_
  have hτ := s.grid.pos (j+1)
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ w.2.1.2.1*‖d‖*τ))
    (le_of_eq (by ring)))
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
