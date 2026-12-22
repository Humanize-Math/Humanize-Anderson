import Critical.AnnulusBallRoute
import Critical.AnnulusBallBuffer

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "touching" => fun x => Room.touch (h₀) l x \ E

theorem price_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {χ : ℝ}
    (hχ : 0 < χ) (hg : 0 < γ) (a : ℕ) (hf : 1 ≤ f) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {j l : ℕ} (hj : j < Tangent.Radii.count N A θ)
      {η b ε D κ K C H c u : ℝ} {o : ℕ} {X : TangentV} {E : Set (ℕ → Ω)},
      l ∈ between s N θ j → A/2 ≤ -w.1 →
      A^(window)*s.grid.t 0 ≤ s.grid.t (l+1) → 0 ≤ ε → 0 ≤ b → c+26 ≤ η →
      PreparedWindow s (window) n b K η C ε D κ o →
      d.Higher X 256 H c → MeasurableSet E →
      d.room.self_of_nhds.cloud (level s N θ (j+1)) n (window) ⊆ E →
      (ν₀).real E ≤ Real.exp (-256*((c+11)*A)) →
      d.room.self_of_nhds.RawCells (level s N θ (j+1)) χ (256*((u+1)+2)) →
      d.room.self_of_nhds.Activation (level s N θ (j+1)) (Real.exp (-γ*A)) →
      d.Tickets hj X l f n a u H E →
      d.SensorPrice X (j+1) l (H + driftSource A γ X) c := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 <| (discount W φ m B hχ a (order (window) (raise))).and
    ((drift_payment (W:=W) (φ:=φ) (m:=m) (B:=B) hg (raise)).and
    ((modest_count (W:=W) (φ:=φ) (B:=B) m).and ((complete_eventually W φ m B).and
    ((Gauge.account W φ m B).and ((loss_eventually (window) (raise) n).and (kinetic_eventually hg))))))
  filter_upwards [eventually_ge_atTop L,buffer_inside (W:=W) (B:=B) m φ hχ,
    eventually_ge_atTop (4*φ.radius)] with N hn hb hφ
  intro A θ M s w d j l hj η b ε D κ K C H c u o X E hl hw ht he hb' hη hp hh hs hbad hx hu hv hr
  obtain ⟨hd,hpay,hm,ho,ha,h₁,h₂⟩ := hL _ (hn.trans d.fit.low)
  have he' : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hw,Real.add_one_le_exp (-w.1)]
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
  have hl' := (Finset.mem_Ico.mp hl).2
  have hj' := (s.scheduled d.fit d.small hj).bound
  have hd' : d.room.self_of_nhds.Discount l a (order (window) (raise)) u := hd _ hu hl' hj' (hb d hj hl)
  exact d.price_slope hj hl' (ho d he' X) hf ht he hb' hp (ha s) (hm s) hh hs hbad hd' hr hx
    (h₁ hH hη) (fun y => (hpay _ hv hl' hj' y (norm_nonneg _)).mono (h₂ X))

end Board
end Gauge
end Critical.Shield.Method.Vary

