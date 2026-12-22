import Critical.AnnulusFreeMovedTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance responseMoveStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.FreeSum
local notation "Op" => UnitTorusOperator
variable {x : UnitTorus} {z z' : ℕ → Ω}

variable {h : s.Room w}

theorem MovedTape.raw (hl : h.MovedTape x z z') (u : UnitTorus) :
    h.raw z' u = h.raw z (u-x) := by
  have hn : h.noise z' u = h.noise z (u-x) := by
    have hu (b : ℕ → Ω) : h.deck 0 (restore W b) 0 = h.noise b := restore_field W φ _ _
    rw [← hu,hl 0,← hu]
    rfl
  rw [h.raw_apply,h.raw_apply,hn]

variable (h : s.Room w)

theorem initial_move (π : Coupling W (shiftNoise x)) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    ∀ᵐ z ∂π.law, ∀ f : UnitTorusL2,
      h.initialJet v s.surface z.2 (torusTranslationIsometry x f) =
        torusTranslationIsometry x (h.initialJet v s.surface z.1 f) := by
  obtain ⟨d⟩ := drive_exists hw v
  have hn : ∀ᵐ z ∂π.law, ∀ n, (d.along n).MovedTape x z.1 z.2 :=
    ae_all_iff.mpr fun n => (d.along n).moved_data π
  have ht : Tendsto d.step atTop (𝓝 0) :=
    (continuous_snd.tendsto (w,(0:ℝ))).comp (d.tends.mono_right nhdsWithin_le_nhds)
  have he : ∀ᶠ n in atTop, d.step n ≠ 0 := d.tends.eventually self_mem_nhdsWithin
  have hc : Chord d.step (fun n => w+d.step n • v) (fun _ => w) w v :=
    Chord.directional v he ht tendsto_const_nhds
  have hr := h.raw_chord s.surface_coupled d.along (fun _ => h) hc
  filter_upwards [h.moved_data π,hn,π.left.quasiMeasurePreserving.ae hr,
    π.right.quasiMeasurePreserving.ae hr] with z hz hm h₁ h₂
  have hs (u : UnitTorus) : h.rawJet v s.surface z.2 u = h.rawJet v s.surface z.1 (u-x) := by
    have ha := (show Continuous (fun g : Field => g u) by fun_prop).continuousAt.tendsto.comp h₂.vel
    have hb := (show Continuous (fun g : Field => g (u-x)) by fun_prop).continuousAt.tendsto.comp h₁.vel
    refine tendsto_nhds_unique (ha.congr fun n => ?_) hb
    simp only [Function.comp_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
      (hm n).raw,hz.raw]
  have hi : h.initialJet v s.surface z.2 =
      torusTranslateOperator x (h.initialJet v s.surface z.1) := by
    unfold initialJet
    change torusMultiplication (L := 1) _ = torusTranslateOperator x
      (torusMultiplication (L := 1) _)
    rw [torusTranslateOperator_multiplication]
    apply congrArg (torusMultiplication (L := 1))
    ext u : 1
    change _ = (v.2.1.1 • (1:Field) - h.rawJet v s.surface z.1) (u-x)
    rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,hs]
    rfl
  intro f
  rw [hi,torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply]

end Room
end Gauge
end Critical.Shield.Method.Vary
