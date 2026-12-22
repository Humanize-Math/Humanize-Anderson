import Critical.AnnulusFreeGradientTwinJitter
import Critical.AnnulusFreeGradientTwinError
import Critical.AnnulusFreeGradientStablePair
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def firstPrice (G L : ℝ) (hk : 0 < κ) (H Z : ℝ) :=
  pairedGain G L * (Real.exp κ * seedPairUnit hk H Z) * Real.sqrt (decayVolume hk)
  + pairedGain G L + G*L*jitter_control.choose*2

private theorem coord_bound (n i : ℕ) (d : Directions n) : ‖coord n i d‖ ≤ ‖d‖ :=
  ((coord n i).le_opNorm d).trans (mul_le_of_le_one_left (norm_nonneg _) (coord_le _ _))

theorem ErrorBudget.origin (e : h.ErrorBudget j c F) (hc : 0 ≤ c) (hf : 0 ≤ F)
    (d : Directions n) :
    c*(‖perturbing (h.seedSheet (coord n) d)‖*F) ≤ |w.2.1.2.1| * ‖d‖*τ := by
  let Q := h.seedSheet (coord n) d
  have hp : ‖perturbing Q‖ ≤ ‖Q‖ :=
    (torusMultiplication_norm_le _).trans ((ContinuousMap.norm_le _ (norm_nonneg Q)).mpr
      fun y => by
        change ‖(Q y : ℂ)‖ ≤ _
        rw [Complex.norm_real]
        exact Q.norm_coe_le_norm y)
  have he := (h.seedSheet_norm (coord n) d).trans
    (mul_le_mul_of_nonneg_left (coord_bound n 0 d) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp.trans he) hf) hc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e.seed (by positivity))
  exact le_of_eq (by ring)

theorem PairedOn.initial (p : h.PairedOn hj z z' S K M C F G L c κ Z H)
    (e : h.ErrorBudget j c F) (hk : 0 < κ) (hz : 0 ≤ Z)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hS : MeasurableSet S)
    (hg : 0 ≤ w.2.1.2.1) (ha : (⌊A⌋₊:ℝ)⁻¹ ≤ 2*w.2.1.2.1)
    (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z') (d : Directions n) :
    c*restricted S (h.incoming (coord n) z d j-h.incoming (coord n) z' d j) ≤
      firstPrice G L hk H Z * (w.2.1.2.1*‖d‖*τ) := by
  have ht := s.grid.pos (j+1)
  have hP := p.gain
  have hu := seedPairUnit_nonneg hk H hz
  have hc := zero_le_one.trans p.base
  have he := e.origin hc p.fee d
  have hs := (h.seedSheet_energy (coord n) d).trans
    (mul_le_mul_of_nonneg_left (coord_bound n 0 d) (abs_nonneg _))
  rw [abs_of_nonneg hg] at hs he
  rw [incoming,incoming,(h₁ d).2 0 (Nat.zero_le _),(h₂ d).2 0 (Nat.zero_le _),
    Finset.sum_range_zero,add_zero,Finset.sum_range_zero,add_zero,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (restricted_add S _ _) hc).trans ?_
  rw [mul_add]
  refine (add_le_add (p.seed hk hz hS (h.seedSheet (coord n) d))
    (p.jitter hG hL hS (coord n) d)).trans ?_
  have hJ := jitter_control.choose_spec.1
  have hb := mul_le_mul (mul_le_mul_of_nonneg_right ha ht.le)
    (coord_bound n (j+1) d) (norm_nonneg _) (by positivity)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_le_mul_of_nonneg_left he hP)) (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
  unfold firstPrice
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
