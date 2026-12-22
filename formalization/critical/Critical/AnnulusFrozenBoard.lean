import Critical.AnnulusFrozenRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)


def frozenSensor (hk : k ≤ endIndex) (X : TangentV) (l : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  scaling w A (r₀) X * ‖(h₀).frozenVectorRate l z (passing w A (r₀) X)
    (d.frozenState hk X z l) x‖

/-- All conclusions use the physical compressed perturbation and a common
reference for decisions. Only the two channel bounds in FrozenRows vary
with the annular motion. -/
theorem frozen_sensor_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles)
    {χ : ℝ} (hχ : 0 < χ) (a n : ℕ) (hf : 1 ≤ f) :
    ∃ c : ℝ, 13 ≤ c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M) {j l : ℕ} (hj : j < Tangent.Radii.count N A θ)
    {η b ε D κ K C H u : ℝ} {o : ℕ} {X : TangentV} {E : Set (ℕ → Ω)},
    l ∈ between s N θ j → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
    ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
    scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
    A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) → 0 ≤ ε → 0 ≤ b → c+26 ≤ η →
    FrozenWindow s (f+2+2*(4*n)) n b K η C ε D κ o →
    MeasurableSet E →
    (∀ z : ℕ → Ω, z ∉ E → Cloud.CompactPast s.grid (fun r => d.room.self_of_nhds.frozenMask r z)
      (level s N θ (j+1)) n (f+2+2*(4*n)) A) →
    d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ (256*((u+1)+2)) →
    d.FrozenRows hj X l f n a u H E →
    Guard ((ν₀).restrict (d.room.self_of_nhds.frozenSafe (level s N θ (j+1))))
      (fun x => d.room.self_of_nhds.frozen_touch l x \ E)
      (d.frozenSensor hj X l) ((A^32)⁻¹*H) := by
  obtain ⟨c,hc,hco⟩ := frozen_coarse W φ m B hp
  obtain ⟨L,hL⟩ := eventually_atTop.1 (frozen_prices W φ m B hχ a n hf)
  refine ⟨c,hc,?_⟩
  filter_upwards [hco,eventually_ge_atTop L,buffer_inside (W:=W) (B:=B) m φ hχ] with N he hN hi
  intro A θ M s w d j l hj η b ε D κ K C H u o X E hl hw hm h₁ h₂ ht hε hb hη hz hs hp' hd hr
  let r := Tangent.Radii.radius N A θ 0
  have hn := s.pos
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h₁) (Real.exp_pos _)
  have hc' : scaling w A r X*‖kinetic (passing w A r X).2.1‖ ≤ Real.exp (c*A)*H := by
    rw [slope_matrix]
    let V := forward r w.2.1.2.1 X
    exact (norm_snd_le V.2.1.2).trans
      ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans
        (h₁.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hn.le)) hH)))))
  have hk := (s.scheduled d.fit d.small hj).bound
  have hl' := (Finset.mem_Ico.mp hl).2
  have hT := d.frozen_tickets hj hl' hr (fun i =>
    he d hw hm X h₁ h₂ ((pause_le s N θ (j+1) i).trans hj) (hl'.le.trans hk)
      Measure.restrict_le_self)
  exact hL A (hN.trans d.fit.low) d.room.self_of_nhds hl' hk Measure.restrict_le_self
    (Shot.factor_pos A r w.2.1.2.1 X) hH hc' ht hε hb hη hz hs (.of_forall hp') hd
    (hi d hj hl) hT

end Board
end Gauge
end Critical.Shield.Method.Vary
