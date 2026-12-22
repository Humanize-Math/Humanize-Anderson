import PaperAlignment.PowerCrudeStrong
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance measurableJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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
local instance measurableJetMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance measurableJetBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

theorem raw_measured : StronglyMeasurable h.raw :=
  (retain.continuous.comp_stronglyMeasurable
    (φ.measurable_sample (Seed.copy W 0) h.data.i.ε).stronglyMeasurable).const_smul w.2.1.2.1

theorem rawJet_measured (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    AEStronglyMeasurable (h.rawJet v s.surface) ν₀ := by
  obtain ⟨d⟩ := drive_exists hw v
  have hd := (tendsto_nhdsWithin_iff.mp d.tends)
  have heq : Chord d.step (fun n => w + d.step n • v) (fun _ => w) w v :=
    Chord.directional _ hd.2 hd.1.snd_nhds tendsto_const_nhds
  have hd := h.raw_chord s.surface_coupled d.along (fun _ => h) heq
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (hd.mono fun _ hz => hz.vel)
  exact ((((d.along n).raw_measured).sub h.raw_measured).const_smul (d.step n)⁻¹).aestronglyMeasurable

theorem jet_global_meas (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (hj : j ≤ s.grid.k) :
    AEStronglyMeasurable (h.jet v s.surface j) ν₀ := by
  induction j with
  | zero =>
    exact multiplication.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (h.rawJet_measured hw v))
  | succ i ih =>
    have hu := ih (Nat.le_of_succ_le hj)
    let T := h.jet v s.surface i
    have he : AEStronglyMeasurable (fun z => h.maskRate i z v (T z)) ν₀ := by
      refine (h.rate_strong hj v hu.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
      filter_upwards [hu.ae_eq_mk] with z hz
      exact congrArg (h.maskRate i z v) hz.symm
    exact hu.add ((s.update i).continuous.comp_aestronglyMeasurable he)

theorem tangent_global_meas (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (hj : j ≤ s.grid.k) :
    AEStronglyMeasurable (fun z => h.tangentJet j z v) ν₀ := by
  let S : Submodule ℝ Input := {
    carrier := {u | AEStronglyMeasurable (fun z => h.tangentJet j z u) ν₀}
    zero_mem' := by simp only [Set.mem_setOf_eq,map_zero]; exact aestronglyMeasurable_const
    add_mem' := by
      intro u v hu hv
      simp only [Set.mem_setOf_eq, map_add] at hu hv ⊢
      exact hu.add hv
    smul_mem' := by
      intro c u hu
      simp only [Set.mem_setOf_eq, map_smul] at hu ⊢
      exact hu.const_smul c }
  let b := Module.finBasis ℝ Input
  have hs : Submodule.span ℝ (Set.range b) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change AEStronglyMeasurable (fun z => onBasis b (fun u => h.jet u s.surface j) z (b i)) ν₀
    simpa [onBasis] using h.jet_global_meas hw (b i) hj
  rw [b.span_eq] at hs
  exact hs (by trivial : v ∈ (⊤ : Submodule ℝ Input))

end Room
end Gauge
end Critical.Shield.Method.Vary
end
