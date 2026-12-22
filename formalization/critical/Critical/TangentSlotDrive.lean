import Critical.TangentSlotChords
import Critical.TangentFlowPulseTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotDriveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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
open Even.Pieces Alarm.OffBall.Collar
variable [StandardBorelSpace Ω]
local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j
local notation "localCost" => m.cost s.grid (⌊A⌋₊:ℝ) j

theorem twin_match (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ} (hr : 0 < r)
    (hu : 2*r + m.padding φ h.data.i s.grid j ≤ R) :
    ∀ᵐ p ∂twins W (testing R x), matchOn j (slotTape p.1) (slotTape p.2) x r := by
  obtain ⟨G,hG,hg⟩ := h.raw_completed hj x hr hu
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae hg,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hg,Twin.same ν₀ hU hG] with p ha hb he
  intro l t ht
  exact (ha l t ht).trans ((congrArg (fun u : Method.Tape j => (u l t).re) he).trans
    (hb l t ht).symm)

theorem twin_jet (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ} (hr : 0 < r + localCost)
    (hu : 2*(r + localCost) + 2*m.padding φ h.data.i s.grid j ≤ R) :
    ∀ᵐ p ∂twins W (testing R x), p.1 ∈ h.safe j → p.2 ∈ h.safe j →
      ∀ f : UnitTorusL2, Inside f x r →
      h.jet v s.surface j p.1 f = h.jet v s.surface j p.2 f := by
  obtain ⟨d⟩ := drive_exists hw v
  have hh : ∀ᵐ z ∂(ν₀).restrict (h.safe j), h.good j z :=
    (ae_restrict_mem (h.safe_meas hj.le)).mono fun _ hz => h.safe_good hz
  have hd := (ae_restrict_iff' (h.safe_meas hj.le)).mp
    (path_differential v hw s.surface_coupled hj.le hh _ d.tends)
  have he (n) : m.padding φ (d.along n).data.i s.grid j ≤ 2*m.padding φ h.data.i s.grid j := by
    have hs : (d.along n).data.i.ε ≤ 2*h.data.i.ε := d.size n
    unfold Method.padding
    refine max_le ?_ ?_
    · refine (mul_le_mul_of_nonneg_right hs φ.radius_nonneg).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left
        (le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)) one_le_two)
  have hb : 0 ≤ m.padding φ h.data.i s.grid j := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae hd,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hd,h.twin_match hj x hr (by linarith),
    ae_all_iff.mpr (fun n => (d.along n).twin_match hj x hr
      ((add_le_add_left (he n) _).trans hu))] with p hp hq ha hg
  intro hu hv f hf
  have h₁ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (hp hu)
  have h₂ := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp
    (hq hv)
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  rw [h.match_potential ha hf,(d.along n).match_potential (hg n) hf]

end Room
end Gauge
end Critical.Shield.Method.Vary

