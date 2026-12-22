import Critical.SpatialTotalTrue

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem physical_heat (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η C : ℝ}, 0 < η → 0 ≤ C →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        (_v : Gauge W φ m B (-w.1)) {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
        Trajectory.Body.Safe β J (-w.1) w.2.1 →
        Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(8*ζ₀.val)*A) ∧
          ∀ z ∉ E, HeatCharge (h.contact hj ht) z s.startTime (-w.1) (Real.exp (η*A)) C := by
  obtain ⟨l,hsc,hin⟩ := ((Spatial.Deep.all_scarce W φ m 2 (by norm_num) hf hh hb hc hδ hu hT).and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro η C hη hC
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and (true_arc (hsc J) (half_pos hη) hC))
  filter_upwards [eventually_ge_atTop M] with A ha s w h v j t hj ht hl he hy hv hp
  obtain ⟨h₁,h₂⟩ := hd _ (ha.trans hl)
  have hv := v.valid hv
  have hi := h₁ _ (record_length v.pos w.2.1) hv
  obtain ⟨E,hE,hp',hh⟩ := h₂ h v hj ht rfl hl he hy hv hi hp
  refine ⟨E,hE,hp'.trans (Real.exp_le_exp.mpr ?_),?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hl (Spatial.Deep.depth_pos ζ₀).le]
  intro z hz
  have hw := Nat.lt_floor_add_one (-w.1)
  rw [he] at hw
  have hM : -w.1 ≤ 2*A := by linarith only [s.large,hw,Nat.floor_le s.pos.le]
  exact (hh z hz).mono (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hM hη.le]))

end Room
end Gauge
end Critical.Shield.Method.Vary

