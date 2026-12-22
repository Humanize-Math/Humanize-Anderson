import Critical.MeterDecay

/-! Operator-norm measurability on the canonical good set follows by
taking a countable sequence of physical difference quotients. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem mask_meas (j : ℕ) : StronglyMeasurable (h.mask j) := by
  let f := m.rule W s.grid h.symbol ⌊A⌋₊
  exact ((f.meas j (h.stage j)).comp (restore_measurable W)).stronglyMeasurable

end Room

theorem potential_meas (s : Gauge W φ m B A) (j : ℕ) (w : Input) :
    StronglyMeasurable (s.potentialAt j w) := by
  by_cases h : s.Room w
  · induction j with
    | zero =>
      have he : s.potentialAt 0 w = fun z =>
          -initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
            (φ.sample (Seed.copy W 0) h.data.i.ε z) := by
        funext z
        rw [h.potential]
        change -initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
          (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z)) = _
        rw [restore_field]
      rw [he]
      exact (Seed.continuous_potential B h.data.i.strength h.data.i.ε
        (h.data.c-1)).neg.comp_stronglyMeasurable
          (φ.measurable_sample (Seed.copy W 0) h.data.i.ε).stronglyMeasurable
    | succ k ih =>
      rw [funext (h.evolve k)]
      exact ih.add ((s.update k).continuous.comp_stronglyMeasurable (h.mask_meas k))
  have he : s.potentialAt j w = fun _ => 0 := by
    funext z
    rw [potentialAt,dif_neg h]
  rw [he]
  exact stronglyMeasurable_const

theorem Differential.meas {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → UnitTorusOperator} {v : Input}
    (h : s.Differential j w v E D) : AEStronglyMeasurable D ((ν₀).restrict E) := by
  let p (n : ℕ) := (w,1/((n:ℝ)+1))
  have hp : Tendsto p atTop (offsets w) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 1/((n:ℝ)+1) ≠ 0; positivity)⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (h p hp)
  exact (((s.potential_meas j (w+(p n).2 • v)).sub (s.potential_meas j w)).const_smul (p n).2⁻¹).aestronglyMeasurable

theorem Room.jet_meas (h : s.Room w) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (v : Input) : AEStronglyMeasurable (h.jet v s.surface j) ((ν₀).restrict (h.safe j)) :=
  (path_differential v hw s.surface_coupled hj
    ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)).meas

end Gauge
end Critical.Shield.Method.Vary
