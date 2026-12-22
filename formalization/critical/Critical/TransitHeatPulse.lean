import Critical.TransitHeatBilinear
import Critical.AlarmTail

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
namespace Backheat
open Finset


variable {b K : ℝ} {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a : Contact Y δ)

def PulseWeight (b K : ℝ) : Prop :=
  ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ {t : ℝ} (ht : 0 < t), s/32 ≤ t → t ≤ s/16 →
    ∀ x : UnitTorus, ‖Decay.weight (screeningDistanceWeight x (Real.sqrt s) b)
      ((s:ℂ) • physicalHeatVector ht x)‖ ≤ K

theorem pulse_weight (hb : 0 ≤ b) : ∃ K : ℝ, 0 ≤ K ∧ PulseWeight b K := by
  obtain ⟨C,hC,h⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := 1/16) (by norm_num : (0:ℝ) < 1/32) hb
  refine ⟨C,hC,?_⟩
  intro s hs hs' t ht h₁ h₂ x
  have hr := Real.sqrt_pos.mpr hs
  have hu := Real.sqrt_le_one.mpr hs'
  have he := Real.sq_sqrt hs.le
  have hp := h hr ht hu (by linarith only [hs',h₂]) (by rw [he]; linarith only [h₁])
    (by rw [he]; linarith only [h₂]) x Set.univ MeasurableSet.univ
  rw [restrictedTorusL2_univ] at hp
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left hp hs.le).trans_eq ?_
  rw [inv_pow,he]
  field_simp

theorem PulseWeight.preimage (hw : PulseWeight b K) (hb : 0 ≤ b) (hs : a.S ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hs' : τ ≤ a.S/32)
    (x : UnitTorus) : Prefilter hτ K 0 (pulse a x) := by
  have ha := a.positive
  have h : 0 < a.S/16 - τ := by linarith only [hs',ha]
  refine ⟨(a.S:ℂ) • physicalHeatVector h x,?_,?_⟩
  · exact (norm_le_radially_weighted (Real.sqrt_pos.mpr ha) (Real.sqrt_le_one.mpr hs)
      hb x _).trans (hw ha hs h (by linarith) (by linarith) x)
  rw [map_smul,physicalHeatVector_add hτ h,pulse]
  have he : physicalHeatVector (L := 1) (add_pos hτ h) x = physicalHeatVector (warm_pos ha) x := by
    congr 1
    ring
  rw [he,sub_self,norm_zero]

theorem PulseWeight.confined (hw : PulseWeight b K) (hb : 0 ≤ b) (hs : a.S ≤ 1)
    (x : UnitTorus) {R : ℝ} (hR : 0 < R) :
    CloseTo x (4*R) (Real.exp (-(2*b/3)*(R/Real.sqrt a.S))*K) (pulse a x) := by
  have ha := a.positive
  have hr := Real.sqrt_pos.mpr ha
  have hp := hw ha hs (warm_pos ha) (by linarith only [ha]) le_rfl x
  obtain ⟨g,hg,_,he⟩ := close_source hr (Real.sqrt_le_one.mpr hs) hb (R/Real.sqrt a.S) hp
  rw [div_mul_cancel₀ _ hr.ne'] at hg
  refine ⟨g,?_,he⟩
  filter_upwards [hg] with y hy
  intro hd
  exact hy (fun hi => by linarith only [hd,hR,show dist y x ≤ R from hi])

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
