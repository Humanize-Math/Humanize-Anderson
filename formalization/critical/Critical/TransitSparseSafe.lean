import Critical.TransitSparseAlign
import Critical.MeterJetMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseSafeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}

namespace Prefix

theorem safe (h : Prefix s t) (h₁ : s.Room w) (h₂ : t.Room w)
    (hj : j < s.grid.k) : h₁.safe j = h₂.safe j := by
  ext z
  have hc : h₁.deck 0 (restore W z) ∈ h₁.clipTape ↔
      h₂.deck 0 (restore W z) ∈ h₂.clipTape := Iff.rfl
  have hf (l : ℕ) (hl : l ∈ Finset.range j) :
      h₁.deck l (restore W z) ∈ h₁.faultTape l ↔
      h₂.deck l (restore W z) ∈ h₂.faultTape l := by
    have hu := Finset.mem_range.mp hl
    rw [h₁.failed_iff,h₂.failed_iff]
    refine exists_congr fun v => ?_
    unfold Room.failure
    rw [h.stages h₁ h₂ (hu.trans hj),(h.common (l+1) (lt_of_le_of_lt hu hj)).2]
    exact h.risk _ _ _ _
  simp only [Room.safe,mem_compl_iff,mem_union,mem_preimage,Function.comp_apply,
    mem_iUnion, hc]
  exact not_congr (or_congr Iff.rfl (exists_congr (fun l =>
    exists_congr (fun hl => hf l hl))))

theorem jet (h : Prefix s t) (h₁ : s.Room w) (h₂ : t.Room w)
    (hj : j < s.grid.k) (hw₁ : ∀ᶠ u in 𝓝 w, s.Room u) (hw₂ : ∀ᶠ u in 𝓝 w, t.Room u)
    (v : Input) :
    h₁.jet v s.surface j =ᵐ[(ν₀).restrict (h₁.safe j)] h₂.jet v t.surface j := by
  have ht := (h.prior j hj).le
  have hd := path_differential v hw₁ s.surface_coupled hj.le
    ((ae_restrict_mem (h₁.safe_meas hj.le)).mono fun _ hz => h₁.safe_good hz)
  have he := path_differential v hw₂ t.surface_coupled ht
    ((ae_restrict_mem (h₂.safe_meas ht)).mono fun _ hz => h₂.safe_good hz)
  rw [← h.safe h₁ h₂ hj] at he
  let p (n : ℕ) := (w,1/((n:ℝ)+1))
  have hp : Tendsto p atTop (offsets w) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 1/((n:ℝ)+1) ≠ 0; positivity)⟩
  have hm := (offsets_move v).comp hp
  filter_upwards [hd p hp,he p hp] with z hz hz'
  refine tendsto_nhds_unique (hz.congr' ?_) hz'
  filter_upwards [hm.eventually hw₁,hm.eventually hw₂] with n hn hn'
  change (p n).2⁻¹ • (s.potentialAt j ((p n).1+(p n).2 • v) z-s.potentialAt j w z) =
    (p n).2⁻¹ • (t.potentialAt j ((p n).1+(p n).2 • v) z-t.potentialAt j w z)
  rw [h.potential h₁ h₂ hj,h.potential (w := (p n).1+(p n).2 • v) hn hn' hj]

end Prefix

end Gauge
end Critical.Shield.Method.Vary
