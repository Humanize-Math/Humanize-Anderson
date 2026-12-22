import Critical.PivotRatio

/-! A common neighborhood controls every readout time, even
when the required stop depends on the nearby parameters. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotArcInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


private theorem continuousOn_loss {X : Type*} [TopologicalSpace X] {D : Set X}
    {I : Set ℝ} (hi : IsCompact I) {F : X × ℝ → ℝ} (h : ContinuousOn F (D ×ˢ I))
    {w : X} (hw : w ∈ D) :
    ∀ᶠ u in 𝓝[D] w, ∀ t ∈ I, F (w,t) ≤ F (u,t)+1 := by
  let G (p : D × I) := F (p.1,p.2)
  have hc : Continuous G :=
    h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property,p.2.property⟩)
  let w₀ : D := ⟨w,hw⟩
  let H (p : D × I) := G (w₀,p.2)-G p-1
  have hh : Continuous H :=
    ((hc.comp (continuous_const.prodMk continuous_snd)).sub hc).sub continuous_const
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp hi
  have hl : ∀ᶠ u in 𝓝 w₀, ∀ t, H (u,t) < 0 :=
    (Trajectory.open_tests H hh).mem_nhds (fun t => by simp [H])
  change ∀ᶠ u in 𝓝[D] (w₀:X), _
  rw [← map_nhds_subtype_val]
  apply eventually_map.mpr
  filter_upwards [hl] with u hu t ht
  have he : F (w,t)-F ((u:X),t)-1 < 0 := hu ⟨t,ht⟩
  linarith only [he]

namespace Gauge
variable (s : Gauge W φ m B A)

theorem all_ratios (hw : w ∈ Plate β J A) :
    ∀ᶠ u in 𝓝[Plate β J A] w, ∀ j ≤ s.grid.k, ∀ t ∈ s.grid.arc j,
      s.ratioAt w j t ≤ s.ratioAt u j t + 1 := by
  have h (j : Fin (s.grid.k+1)) :
      ∀ᶠ u in 𝓝[Plate β J A] w, ∀ t ∈ s.grid.arc j.val,
        s.ratioAt w j t ≤ s.ratioAt u j t + 1 :=
    continuousOn_loss isCompact_Icc (s.ratio_joint J (Nat.le_of_lt_succ j.isLt)) hw
  filter_upwards [eventually_all.mpr h] with u hu j hj
  exact hu ⟨j,Nat.lt_succ_of_le hj⟩

end Gauge
end Critical.Shield.Method.Vary
