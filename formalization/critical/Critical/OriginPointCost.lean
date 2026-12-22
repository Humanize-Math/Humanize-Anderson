import Critical.OriginPointMask

/-! A common local integral estimate for the mean response. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPointCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc
open Outer.Modulation
local notation "H" => UnitTorusL2
local notation "ν₁" => Seed.product P

theorem point_bound (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : s.grid.firstFace y < s.grid.k) (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1)
    (ht : (c₀).S = σ^2) (x : Velocity MatrixData) (v : Input)
    (hv : forward σ w.2.1.2.1 x = v)
    {F : (ℕ → Ω) → ℂ} {Y : (ℕ → Ω) → ℝ} (hf : Majorized ν₁ F C)
    (hi : IntegrableOn Y (h.safe (k₀)) ν₀)
    (hd : ∀ z ∈ h.safe (k₀), h.weightAt v z ≤ L) (hl : 0 ≤ L)
    (he : ∀ z ∈ h.safe (k₀), p.responseAt h v 0 z - Y z =
      (F z).re - (p.insertionAt h v 0 z).re) :
    |p.spectrum h hw σ x 0 - ∫ z in h.safe (k₀), Y z ∂ν₀| ≤
      C + (∫ z, h.totalBill σ (k₀) z ∂ν₀) * L := by
  obtain ⟨U,hu',hb,hf'⟩ := hf
  let Q := fun z => U z + h.totalBill σ (k₀) z * L
  have hc := (h.totalBill_int σ (k₀)).mul_const L
  have hq : Integrable Q ν₀ := hu'.add hc
  have hq' : ∀ z, 0 ≤ Q z := fun z => add_nonneg
    ((norm_nonneg _).trans (hf' z)) (mul_nonneg (h.totalBill_nn _ _ z) hl)
  have he' := setIntegral_le_integral hq (.of_forall hq') (s := h.safe (k₀))
  rw [p.spectrum_expansion,hv,← integral_sub (p.response_int h hw v 0) hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hq.integrableOn ?_).trans (he'.trans ?_)
  · filter_upwards [ae_restrict_mem (h.safe_meas p.bound),
      ae_restrict_of_ae (h.one_mask hw v hj p.arc hs hu hπ ht)] with z hz hZ
    have hh : ‖p.insertionAt h v 0 z‖ ≤ h.totalBill σ (k₀) z * L :=
      (hZ (h.safe_good hz)).trans (mul_le_mul_of_nonneg_left (hd z hz) (h.totalBill_nn _ _ z))
    rw [he z hz,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans (hf' z))
      ((Complex.abs_re_le_norm _).trans hh))
  · unfold Q
    rw [integral_add hu' hc,integral_mul_const]
    exact add_le_add hb le_rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
