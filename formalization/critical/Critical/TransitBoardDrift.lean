import Critical.TangentDuoDrift
import Critical.TangentDuoTable
import Critical.TransitBoardScale

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBoardDriftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData


namespace FlatBoard

variable {h : g.Room (-M,x,0)} {H Z : ℝ} {X : Bloc}

local notation "endTime" => -β*M
local notation "a₀" => Tangent.Radii.radius M M θ 0
local notation "n₁" => g.grid.firstFace (endTime)

variable (d : FlatBoard h θ D₀)

/-- Differential estimates on the whole interval at a fixed cutoff. The
covariance is left unscaled, which includes the case of zero total height. -/
def FixedRates (X : Bloc) (K Z H : ℝ) : Prop :=
  let r := d.grid.atTime 0
  let V := h.records (a₀) X
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (n₁) r (endTime)
    (fun n t =>
      ‖h.kineticForce (a₀) X n t‖ ≤ Cubic.Feed.endSlope K M Z r (endTime) t
        ‖h.kineticTrace (a₀) X n t‖ ∧
      (t < (endTime) →
        |Cubic.Feed.Scalar.response law₀ (Readout.reference h.data) t (V n t) 1| ≤
          Cubic.Feed.endSlope K M (H/M) r (endTime) t |Cubic.Feed.Scalar.mark law₀ (V n t) 1|))

def FixedJumps (X : Bloc) (Z H : ℝ) : Prop :=
  let f := g.grid.firstFace (d.grid.atTime 0)
  let V := h.records (a₀) X
  Cubic.jumps g.grid.logPoint (h.kineticTrace (a₀) X) f (n₁) ≤ Z ∧
  ∀ y ≤ (endTime), d.grid.atTime 0 ≤ y → y < (endTime) →
    Cubic.jumps g.grid.logPoint (fun n t => Cubic.Feed.Scalar.mark law₀ (V n t) 1)
      f (g.grid.firstFace y) ≤ H/M

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {d}

theorem FixedRates.rows (hr : d.FixedRates X K Z H) (hj : d.FixedJumps X Z H)
    (hm : MovingProbes m) (hk : 0 ≤ K) (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (h₀ : ‖d.terminalRows.z 0 X‖ ≤ K*Z)
    (h₁ : |d.terminalRows.b 0 X| ≤ K*(H/M)) :
    (∀ i ≤ d.grid.part.count,
      ‖d.terminalRows.z i X‖ ≤ Cubic.Feed.endPrice K K*Z) ∧
    ∀ i < d.grid.part.count, |d.terminalRows.b i X| ≤ Cubic.Feed.endPrice K K/M*H := by
  let t := a₀
  let r := d.grid.atTime 0
  let V := h.records t X
  let q₀ := g.flat_shot d.grid 0
  let q₁ := g.flat_shot d.grid d.grid.part.count
  have hq₁ : (endTime) ∈ g.grid.arc (g.grid.firstFace (endTime)) := by
    rw [← d.grid.last]
    exact q₁.arc
  have hn := g.pos
  have hlen (i : ℕ) : d.grid.atTime i-r ≤ 3*M := by
    have hi := (d.grid.interval i).2
    have hstart : -2*M ≤ r := by
      unfold r
      rw [d.grid.first]
      exact d.grid.fit.first_interval.1
    linarith only [hi,hstart,hn,mul_pos q.beta hn]
  constructor
  · intro i _
    let q₂ := g.flat_shot d.grid i
    have hy : r ≤ d.grid.atTime i := d.grid.ordered (Nat.zero_le _)
    have ht := (d.grid.interval i).2
    have hi := g.grid.first_le (hy.trans q₂.arc.2)
    have hk' := g.grid.first_le (ht.trans hq₁.2)
    have h₁' : Cubic.jumps g.grid.logPoint (h.kineticTrace t X)
        (g.grid.firstFace r) (g.grid.firstFace (d.grid.atTime i)) ≤ Z := by
      refine le_trans ?_ hj.1
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
      intro n hn'
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn').1,(Finset.mem_Ico.mp hn').2.trans_le hk'⟩
    change ‖q₂.kineticRow h d.room t X‖ ≤ _
    rw [← h.kineticTrace_row d.room q₂]
    refine Cubic.Feed.end_estimate (Y:=h.kineticTrace t X) (F:=h.kineticForce t X)
      g.grid.logPoint_mono hk hn hz hk q₀.arc q₂.arc hi hy ht (hlen i) ?_ ?_ h₁'
    · rw [h.kineticTrace_row d.room q₀]
      exact h₀
    intro n hn' z hz hu
    exact ⟨h.kineticTrace_deriv d.room hm t X (hn'.2.trans q₂.bound) hz,
      (hr n ⟨hn'.1,hn'.2.trans hk'⟩ z hz ⟨hu.1,hu.2.trans ht⟩).1⟩
  intro i hi'
  let q₂ := g.flat_shot d.grid i
  let Y := fun n u => Cubic.Feed.Scalar.mark law₀ (V n u) 1
  have hy : r ≤ d.grid.atTime i := d.grid.ordered (Nat.zero_le _)
  have ht : d.grid.atTime i < (endTime) := by
    refine lt_of_lt_of_le ?_ (d.grid.interval (i+1)).2
    rw [FlatGrid.atTime, FlatGrid.atTime,min_eq_left hi'.le,
      min_eq_left (show i+1 ≤ d.grid.part.count from hi')]
    have hs' := (d.grid.part.widths i hi').1
    linarith only [hs',mul_pos d.grid.fit.power (Real.log_pos d.grid.fit.positive)]
  have hi := g.grid.first_le (hy.trans q₂.arc.2)
  have hk' := g.grid.first_le (ht.le.trans hq₁.2)
  have h₀' : ‖Y (g.grid.firstFace r) r‖ ≤ K*(H/M) := by
    change ‖Cubic.Feed.Scalar.mark law₀ (h.records t X (g.grid.firstFace r) r) 1‖ ≤ _
    rw [Real.norm_eq_abs,(q₀.scalar_start h d.room t 1 X).2,div_one]
    exact h₁
  have he : |q₂.varianceRow h d.room t X| =
      ‖Y (g.grid.firstFace (d.grid.atTime i)) (d.grid.atTime i)‖ := by
    unfold Y V
    rw [Real.norm_eq_abs,(q₂.scalar_start h d.room t 1 X).2,div_one]
  change |q₂.varianceRow h d.room t X| ≤ _
  rw [he,show Cubic.Feed.endPrice K K/M*H = Cubic.Feed.endPrice K K*(H/M) by ring]
  refine Cubic.Feed.end_estimate (Y:=Y) (F:=fun n u =>
      Cubic.Feed.Scalar.response law₀ (Readout.reference h.data) u (V n u) 1)
    g.grid.logPoint_mono hk hn (by positivity) hk q₀.arc q₂.arc hi hy ht.le (hlen i)
    h₀' ?_ (hj.2 _ ht.le hy ht)
  intro n hn' z hz hu
  have hl := hn'.2.trans q₂.bound
  have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
    Cubic.Feed.loops_of_active (h.active hl hz) (h.safe_meas hl)
      (h.finite_jet d.room hl (forward t x.2.1 X)) (h.records_balanced hm t X hl hz)
  refine ⟨Cubic.Feed.Scalar.mark_deriv hs₀ 1,?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (hr n ⟨hn'.1,hn'.2.trans hk'⟩ z hz ⟨hu.1,hu.2.trans ht.le⟩).2 (hu.2.trans_lt ht)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
