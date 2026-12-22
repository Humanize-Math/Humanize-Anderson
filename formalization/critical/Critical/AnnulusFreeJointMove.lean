import Critical.AnnulusFreeEvent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCplJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem coupled_move (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (v : Input) (hj : j ≤ s.grid.k) (x : UnitTorus) :
    ∃ ν : Measure ((ℕ → Ω) × (ℕ → Ω)), MeasurePreserving Prod.fst ν (ν₀) ∧
      MeasurePreserving Prod.snd ν (ν₀) ∧ ∀ᵐ z ∂ν, h.MovedTape x z.1 z.2 ∧
        (z.1 ∈ h.safe j → ∀ f : UnitTorusL2,
          h.tangentJet j z.2 v (torusTranslationIsometry x f) =
            torusTranslationIsometry x (h.tangentJet j z.1 v f)) := by
  obtain ⟨d⟩ := drive_exists hw v
  let b : ℕ → Cutoff := fun n => Nat.casesOn n h.data.i (fun i => (d.along i).data.i)
  obtain ⟨ν,h₁,h₂,hν⟩ := translated_tapes W φ m s.grid b x
  have hh : ∀ᵐ z ∂(ν₀).restrict (h.safe j), h.good j z :=
    (ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz
  have hd := (ae_restrict_iff' (h.safe_meas hj)).mp
    ((path_differential v hw s.surface_coupled hj hh _ d.tends).and (h.tangentJet_eq hw hj v))
  refine ⟨ν,h₁,h₂,?_⟩
  filter_upwards [hν,h₁.quasiMeasurePreserving.ae hd,h₂.quasiMeasurePreserving.ae hd]
    with z hz hp hq
  have hu : h.MovedTape x z.1 z.2 := hz 0
  have hv (n) : (d.along n).MovedTape x z.1 z.2 := hz (n+1)
  refine ⟨hu,?_⟩
  intro hs f
  have hs' := (hu.safe hm j).mpr hs
  rw [(hp hs).2,(hq hs').2]
  let T := torusTranslationIsometry x
  have hl := T.continuous.continuousAt.tendsto.comp
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp (hp hs).1)
  have hr := (ContinuousLinearMap.apply ℂ UnitTorusL2 (T f)).continuous.continuousAt.tendsto.comp
    (hq hs').1
  refine tendsto_nhds_unique (hr.congr fun n => ?_) hl
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,T]
  rw [hu.potential hm,(hv n).potential hm]
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,map_sub]

end Room
end Gauge
end Critical.Shield.Method.Vary
