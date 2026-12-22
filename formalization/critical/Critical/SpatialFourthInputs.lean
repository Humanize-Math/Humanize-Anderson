import Critical.SpatialFourthTerminal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthInputsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthInputsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthInputsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot Spatial.Gate
variable {U V C F S : ℝ} {k i J : ℕ}

def amplitudeRate (φ : UnitTorusMollifier) (m : Method q.setup) (A : ℝ) :=
  (sizeRate φ + sizeRate m.d.φ) * Real.exp (6*A)

def transportRate (m : Method q.setup) (A : ℝ) :=
  (β/2)^2 * Shot.speed m A

theorem plane_gradient_costs (φ : UnitTorusMollifier) (m : Method q.setup)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      A ≤ -w.1 → ∀ π : ℕ → H →L[ℝ] RealTorusL2, (∀ i, ‖π i‖ ≤ 1) →
      ∀ K, RateProbes s K →
      h.PlaneCost π K (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)) := by
  have he : Tendsto (fun A : ℝ => Real.exp (-A)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const φ.radius
  filter_upwards [channels_rate (W:=W) (B:=B) φ m, combined_small (W:=W) (B:=B) (H:=H) φ m,
    Gauge.account W φ m B, eventually_ge_atTop (1:ℝ),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with A hL hd ha h₁ ht
  intro s w h hA π hπ K hp
  have hε : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
    rw [hu]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hA)) φ.radius_nonneg) ht
  have hf : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast ((Nat.one_le_floor_iff A).mpr h₁)
  refine ⟨hp,hf,?_,?_,?_,hπ,hL h hε,hd h hε π hπ⟩
  · have hh := sizeRate_nn φ
    have hg := sizeRate_nn m.d.φ
    unfold amplitudeRate transportRate Shot.speed
    exact ⟨by positivity,by positivity, by positivity⟩
  · rw [← (show h.data.g = w.2.1.2.1 by rw [data,(values _ _ h.inside).2.1])]
    rw [abs_of_nonneg ((div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)).trans h.coupling_min)]
    exact h.coupling_max
  · refine (ha s).start.trans_eq ?_
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf

end Room
end Gauge
end Critical.Shield.Method.Vary
