import Critical.AnnulusFreeGradientOperator

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {h} {Q : C(UnitTorus,ℝ)}
private theorem scaled_link_control {f b u d X : ℝ} (_hf : 0 ≤ f) (hC : 0 ≤ C)
    (_hd : 0 ≤ d) (_hu : 0 ≤ u) (hb : 0 < b) (hX : X ≤ 3*(f*u+ρ*d))
    (hk : 0 < κ) :
    C * Real.sqrt (decayVolume hk) * X / b ≤
      linkGain hk C * f * (u / b) + (0 + linkGain hk C * ρ * (d / b)) := by
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ C*Real.sqrt (decayVolume hk))) hb.le).trans_eq ?_
  unfold linkGain
  ring

theorem LinkEntry.layer (hj : j < s.grid.k) (hi : i < j)
    (hk : 0 < κ) (hc : 0 ≤ C) (hρ : 0 ≤ ρ) (hs : ρ ≤ 1) (hq : 1 ≤ q₀ * ρ^2)
    (he : Real.exp (-κ * rangeFactor s) ≤ ρ^2)
    (hr : 0 < r) (ha : |a| * (r₁) ≤ κ*r)
    (hl : h.LinkEntry z i j Q κ C ρ) (x : UnitTorus) (n : ℕ) :
    restricted (h.feasible z q₀ (n+1) j) (tilt a r x (h.fed z i j Q))/τ ≤
      linkGain hk C * scaleFraction s i j *
        (restricted (h.feasible z q₀ n i) (tilt a r x Q) / σ₀) +
        (0 + linkGain hk C * ρ * (Spatial.Gate.energy (tilt a r x Q) / σ₀)) := by
  have hp := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hσ := s.grid.pos (i+1)
  have hn := energy_nn (tilt a r x Q)
  have h₀ := restricted_nn (h.feasible z q₀ n i) (tilt a r x Q)
  have hf : 0 ≤ scaleFraction s i j := div_nonneg (Real.sqrt_nonneg _) hp.le
  rcases le_or_gt τ (q₀*σ₀) with ht|ht
  · have hh := fraction_size hj hi
    have hu := restricted_le (h.feasible z q₀ n i) (tilt a r x Q)
    refine (hl.into hk hc hρ hr ha x n (h.feasible z q₀ n i) (feasible_meas _) hρ ?_).trans ?_
    · intro y hy hy' v hv
      unfold feasible at hy
      rw [zone,Set.mem_setOf] at hy
      have hw : rangeFactor s * (r₁) ≤ dist v y := le_of_not_gt (mt (hy hy' i hi ht v) hv)
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        ((le_div_iff₀ hp).mpr hw) (neg_nonpos.mpr hk.le))).trans he
    rw [mul_assoc (C * Real.sqrt _)]
    refine scaled_link_control hf hc hn h₀ hσ ?_ hk
    nlinarith only [mul_nonneg hf h₀,mul_le_mul_of_nonneg_left hu hρ,
      mul_le_mul_of_nonneg_right hh (mul_nonneg hρ hn),
      mul_le_mul_of_nonneg_right hs (mul_nonneg hρ hn)]
  · have hh := fraction_small hρ hq ht
    refine (hl.into hk hc hρ hr ha x n ∅ MeasurableSet.empty zero_le_one ?_).trans ?_
    · intro y _ _ v _
      rw [one_pow]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hk.le) (div_nonneg dist_nonneg hp.le))
    rw [mul_assoc (C * Real.sqrt _),restricted_zero,zero_add,one_mul]
    refine scaled_link_control hf hc hn h₀ hσ ?_ hk
    nlinarith only [mul_nonneg hf h₀,mul_le_mul_of_nonneg_right hh hn,mul_nonneg hρ hn]

end Room
end Gauge
end Critical.Shield.Method.Vary
