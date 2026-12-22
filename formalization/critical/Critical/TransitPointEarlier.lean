import Critical.TransitPointArc

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointEarlierInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


def restartAllowance (C K R H : ℝ) :=
  let M := prepSize (a₀) (b₀) (price s i₀ j₀) C
  let E := leak ⌊A⌋₊ * price s i₀ j₀ * columnSize (a₀) C
  let F := columnSize (a₀) C
  3*(initialWeight (a₀) (b₀) M ^ 2*K^2 + tailWeight (a₀) (b₀) M E ^ 2*R^2 +
      updateWeight (a₀) F ^ 2*H^2)

theorem points_of_earlier (hw : ∀ᶠ u in 𝓝 w, s.Room u) {v : Input}
    {U V : (ℕ → Ω) → UnitTorusOperator} {D τ C K R H : ℝ}
    (hτ : 0 < τ) (hi : i₀ ≤ j₀) (hs : τ ≤ s.grid.t i₀/(⌊A⌋₊:ℝ)^2)
    (ha : τ < (a₀).S/16) (hb : τ ≤ (b₀).S/16)
    (hc : ∀ t : UnitTorus, ‖physicalHeatVector (L := 1) (sub_pos.mpr ha) t‖ ≤ C)
    (hm : AEStronglyMeasurable V ν)
    (hK : Cost ν (fun z => energy hτ (r.terminal h v (r.shiftedJet h v U) z)) K)
    (hR : Cost ν (fun z => ‖r.terminal h v (r.shiftedJet h v U) z‖^2) R)
    (hH : Cost ν (fun z => ‖p.shiftedJet h v V z - r.shiftedJet h v U z‖^2) H)
    (hd : p.restartAllowance r h C K R H ≤ D^2) :
    p.Points h v V D := by
  refine ⟨hm,.of_forall fun t => ?_⟩
  have he : (a₀).b.ref.D = (b₀).b.ref.D :=
    (h.kinetic_stage j₀).trans (h.kinetic_stage i₀).symm
  exact point_cost (a₀) (b₀) (v := v.2.1)
    (V := p.shiftedJet h v V) (U := r.shiftedJet h v U)
    he (.of_forall (p.legs r h hτ hi hs ha hb hc))
    (p.terminal_meas h hw v hm) hK hR hH hd t

end Gauge.Shot
end Critical.Shield.Method.Vary
