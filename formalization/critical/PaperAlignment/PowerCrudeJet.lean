import PaperAlignment.PowerCrudeInduct
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jetDriveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

omit [StandardBorelSpace Ω] in
theorem match_raw {z z' : ℕ → Ω} {x : UnitTorus}
    (hm : matchOn j (slotTape z) (slotTape z') x R)
    {t : UnitTorus} (ht : dist t x ≤ R) : h.raw z t = h.raw z' t := by
  have he := hm 0 t ht
  simp only [restoredTape,Function.comp_apply,Method.data,Fin.val_zero,Method.entry,
    restore_field] at he
  rw [h.raw_apply,h.raw_apply,noise,noise,he]

theorem twin_jet_global (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ} (hr : 0 < r + localCost)
    (hu : 2*(r + localCost) + 2*m.padding φ h.data.i s.grid j ≤ R) :
    ∀ᵐ p ∂twins W (testing R x), 
      ∀ f : UnitTorusL2, Inside f x r →
      h.jet v s.surface j p.1 f = h.jet v s.surface j p.2 f := by
  obtain ⟨d⟩ := drive_exists hw v
  have hd := (tendsto_nhdsWithin_iff.mp d.tends)
  have heq : Chord d.step (fun n => w + d.step n • v) (fun _ => w) w v :=
    Chord.directional _ hd.2 hd.1.snd_nhds tendsto_const_nhds
  have hd := h.raw_chord s.surface_coupled d.along (fun _ => h) heq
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
  refine h.jet_match v hj.le ha ?_
  intro t ht
  have h₁ := (ContinuousMap.evalCLM ℂ t).continuous.continuousAt.tendsto.comp hp.vel
  have h₂ := (ContinuousMap.evalCLM ℂ t).continuous.continuousAt.tendsto.comp hq.vel
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  change (d.step n)⁻¹ • ((d.along n).raw p.1 t - h.raw p.1 t) =
    (d.step n)⁻¹ • ((d.along n).raw p.2 t - h.raw p.2 t)
  rw [h.match_raw ha ht,(d.along n).match_raw (hg n) ht]

theorem twin_tangent_global (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hj : j < s.grid.k) (x : UnitTorus) {r R : ℝ} (hr : 0 < r + localCost)
    (hu : 2*(r + localCost) + 2*m.padding φ h.data.i s.grid j ≤ R) :
    ∀ᵐ p ∂twins W (testing R x),
      ∀ f : UnitTorusL2, Inside f x r →
      h.tangentJet j p.1 v f = h.tangentJet j p.2 v f := by
  let b := Module.finBasis ℝ Input
  filter_upwards [ae_all_iff.mpr fun i => h.twin_jet_global hw (b i) hj x hr hu] with p hp f hf
  let F := (ContinuousLinearMap.apply ℂ UnitTorusL2 f).restrictScalars ℝ
  have he : F.toLinearMap.comp (h.tangentJet j p.1) =
      F.toLinearMap.comp (h.tangentJet j p.2) := by
    refine b.ext fun i => ?_
    change onBasis b (fun u => h.jet u s.surface j) p.1 (b i) f =
      onBasis b (fun u => h.jet u s.surface j) p.2 (b i) f
    simpa [onBasis] using hp i f hf
  exact DFunLike.congr_fun he v

end Room
end Gauge
end Critical.Shield.Method.Vary
end
