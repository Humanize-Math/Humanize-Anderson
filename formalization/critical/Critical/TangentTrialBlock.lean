import Critical.TangentDuoCrudeBlock
import Critical.TangentTrialPower

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointTrialBlockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}

open Shot
open scoped ContinuousMap

open VaryMatrix

namespace Shot
open Tangent Tangent.Match Tangent.Even Room
open Lifts (MatrixData)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {n : ℕ} {t : ℝ} (p : s.Shot t) (a : s.Room w)
    {r : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}
    {E F : Set (ℕ → Ω)} {Y : ℝ}
local notation "k₀" => s.grid.firstFace t
local notation "a₀" => a.contact p.bound p.arc
local notation "PT" => UnitTorus × UnitTorus


theorem trial_split (u : PT) (z : ℕ → Ω) :
    ‖p.blockEntry a r X U u z‖ ≤
      ‖Reading.report (a₀).positive (Shot.sandwich (a₀) z (forward r w.2.1.2.1 X).2.1
        (a.tangentJet (k₀) z (forward r w.2.1.2.1 X))) u‖ +
      ‖Reading.jump (a₀) z (U z) u‖ := by
  let V := Shot.sandwich (a₀) z (forward r w.2.1.2.1 X).2.1 (a.tangentJet (k₀) z (forward r w.2.1.2.1 X))
  let T := Room.sandwiched (a₀) z (U z)
  have he : p.blockRow a r X U z = V + T := by
    change p.tangentMap a z ((forward r w.2.1.2.1 X)) + T = _
    rfl
  change ‖Reading.report (a₀).positive (p.blockRow a r X U z) u‖ ≤ _
  rw [he]
  have h₁ : Reading.report (a₀).positive (V+T) u =
      Reading.report (a₀).positive V u + Reading.report (a₀).positive T u := by
    simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
      inner_add_right,mul_add]
  rw [h₁]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [Room.pulse_jump_eq,Reading.report,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (a₀).positive.le 3)]

theorem trial_estimate (hd : Room.CrudeReady m B A (n+2))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hm : Bound ν₀ 128 a.width (A^5/s.startTime)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hchain : ∀ z ∉ F, ∀ c : ℝ, ∀ i < (k₀), a.feasible z c n i = Set.univ)
    (hj : ∀ u : PT, Capped ((ν₀).restrict (a.safe (k₀) ∩ Eᶜ)) 128
      (fun z => Reading.jump (a₀) z (U z) u) Y)
    (hb : ∀ u : PT, Capped ((ν₀).restrict (E ∪ F)) 128 (p.blockEntry a r X U u) ‖(forward r w.2.1.2.1 X)‖) :
    (p.blockNorm a r X U).toReal ≤
      ((Real.exp t)^2 * (Real.exp ((2+β/8)*A)*‖(forward r w.2.1.2.1 X)‖) + Y) + ‖(forward r w.2.1.2.1 X)‖ := by
  refine p.crude_total a (hE.union hF) ?_ hb
  intro u
  let S := a.safe (k₀) ∩ (E ∪ F)ᶜ
  let C := (Real.exp t)^2 * (Real.exp ((2+β/8)*A)*‖(forward r w.2.1.2.1 X)‖)
  have h₁ : Capped ((ν₀).restrict S) 128 (fun z =>
      Reading.report (a₀).positive (Shot.sandwich (a₀) z (forward r w.2.1.2.1 X).2.1 (a.tangentJet (k₀) z (forward r w.2.1.2.1 X))) u) C := by
    apply (hd.trial_sandwich hw hg hm p.bound p.arc (forward r w.2.1.2.1 X) hF hchain u).mono_measure
    have hsub : S ⊆ a.safe (k₀) ∩ Fᶜ := fun _ hz => ⟨hz.1,fun h => hz.2 (Or.inr h)⟩
    exact Measure.restrict_mono hsub le_rfl
  have he : S ⊆ a.safe (k₀) ∩ Eᶜ := fun _ hz => ⟨hz.1,fun h => hz.2 (Or.inl h)⟩
  have h₂ := (hj u).mono_measure (Measure.restrict_mono he le_rfl)
  exact h₁.split h₂ (by decide) (.of_forall fun z => p.trial_split a u z)

end Shot
end Gauge
end Critical.Shield.Method.Vary
