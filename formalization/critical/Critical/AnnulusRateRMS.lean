import Critical.AnnulusRateLaw
import Critical.ResetChargeLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateRMSFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

theorem response_rms {R₀ t : ℝ} (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hp : w ∈ Plate β J A) (hs : Through (s.rolling (-w.1) w.2.1) P y R)
    (hR : 5*R < R₀) (hβ : y < -β*(-w.1))
    (hm : ∀ M ≥ A, Reset.Available W φ m B (2*J) R₀ M)
    (ht : 0 < t) (hτ : s.startTime ≤ 9*t) (hu : 24*Real.sqrt t ≤ 1/2) :
    Reset.GoodRMS (ν₀) (h.contact hj hy).response t β (-w.1) := by
  let a := s.rolling (-w.1) w.2.1
  have hf : Face a y j := ⟨hj,hy⟩
  have hi : Reset.StrictPrefix a P j y R₀ := fun l hl u ht hle =>
    (hs l (hl.trans hj) u ht hle).trans_lt (mul_lt_mul_of_pos_right hR a.i.variance_pos)
  obtain ⟨b,hb⟩ := Reset.rolling_solution s hp.2.2 hp.1 hp.2.1 hj hy
  have hr : Reset.GoodRMS (supply P) b.response t β (-w.1) := by
    rcases hp.2.1.eq_or_lt with he|hl
    · obtain ⟨d⟩ := Reset.select s he hm hp.2.2 hβ.le hf (.inl hi)
      exact d.rms hf hb ht hτ hu
    have hc := (Nat.floor_eq_iff (s.pos.le.trans hp.1)).mpr
      ⟨(Nat.floor_le s.pos.le).trans hp.1,hl⟩
    have hv := (hm _ hp.1).interior s hp.2.2 hp.1 hc hβ hf (.inl hi)
    exact Reset.enlarge_estimate (hv.2 b hb).1 ht hτ hu
  exact hr.change_law b.response_meas (h.contact hj hy).response_meas
    (h.response_law hj hy hp.1 hb)

theorem heat_rms_raw {R₀ : ℝ} (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hp : w ∈ Plate β J A) (hs : Through (s.rolling (-w.1) w.2.1) P y R)
    (hR : 5*R < R₀) (hβ : y < -β*(-w.1))
    (hm : ∀ M ≥ A, Reset.Available W φ m B (2*J) R₀ M)
    {l : ℕ} (hl : l < j) (hn : 24*Real.sqrt (s.grid.t (l+1)) ≤ 1/2)
    (hn₀ : s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 ≤ 1) :
    let Φ := Sync.heat (s.grid.pos (l+1)) s.rolling_good.2.1.1
    let C := Reset.heat_rms.choose
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*A) ∧
      ∀ z ∉ E, ∀ᵐ u ∂(volume : Measure UnitTorus),
        ‖Φ ((h.contact hj hy).response z) u‖ ≤ C*A^4+25^4*Real.exp (β*(-w.1)/200) := by
  intro Φ C
  have ht := s.grid.pos (l+1)
  have he := s.grid.first (l+1) (hl.trans_le hj)
  obtain ⟨E,hE,hp',hh⟩ := h.response_rms hj hy hp hs hR hβ hm ht (by linarith only [he,ht]) hn
  refine ⟨E,hE,hp'.trans (Real.exp_le_exp.mpr (by linarith only [hp.1])),?_⟩
  intro z hz
  obtain ⟨hC,hc⟩ := Reset.heat_rms.choose_spec
  filter_upwards [hc ht s.rolling_good.2.1.1 hn₀ _ (hh z hz)] with u hu
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le s.pos.le) 4) hC) le_rfl)

end Room
end Gauge
end Critical.Shield.Method.Vary
