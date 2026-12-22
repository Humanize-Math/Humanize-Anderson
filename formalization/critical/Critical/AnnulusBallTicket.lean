import Critical.AnnulusBallArith

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallTicketFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ticket (hk : k ≤ endIndex) (hi : i < level s N θ k) (p : ℕ) (η : ℝ)
    (ha : s.Account (Real.exp (2*A))) (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A))
    (hh : d.Higher X 256 H c) (hs : MeasurableSet E)
    (hd : (h₀).Discount l a v u) (hp : d.Ahead hk X hi l a v u H E)
    (hu : d.History hk X i l a v u H E) (hR : t₀ ≤ A^o*s.grid.t (i+1)) :
    ∃ Z : (ℕ → Ω) → ℝ, (∀ᵐ z ∂d.pointLaw k,
      ∀ r ≤ level s N θ k, ‖d.beforeFace hk X i z r‖ ≤ Z z) ∧
      Guard (d.pointLaw k) (touching)
        (fun z x => A^p*d.prePrice hk X l (hi.trans_le (s.scheduled d.fit d.small hk).bound)
          η (Z z) z x + d.recent hk X i l z x) (loss o p v A c η H) := by
  obtain ⟨R,Z,hM,hP,hC,hZ⟩ := d.paused_error ha hm hk hi (by decide : (256:ℕ) ≠ 0) hh η
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
  have hr : Guard (d.pointLaw k) (touching) (fun z _ => R z) (Real.exp ((c+25-η)*A)*H) :=
    ⟨fun z _ => R z,hM.comp measurable_fst,fun z _ => hP z,
      fun z => ⟨R z,fun _ => le_rfl⟩,fun _ => (hC.limit (q:=128) (by decide)).mono_measure
        Measure.restrict_le_self,Eventually.of_forall fun _ _ _ => le_rfl⟩
  have hv := ((d.area_paid hk hi hH hd hp hs hR).add hr).scale (pow_nonneg s.pos.le p)
  obtain ⟨Y,hY,hy,hb,hc,hm'⟩ := hv.add (d.recent_paid hk hH hd hu)
  refine ⟨Z,hZ.mono (fun _ hz => hz.1),Y,hY,hy,hb,hc,?_⟩
  filter_upwards [hZ,hm',(d.early_meas hk X hi).ae_eq_mk] with z hz ht he
  intro x hx
  change d.earlyOperator hk X (hi.trans_le (s.scheduled d.fit d.small hk).bound) z =
    d.faceVersion hk X hi z at he
  have he' := hz.2 l x
  rw [he] at he'
  exact (add_le_add (mul_le_mul_of_nonneg_left he' (pow_nonneg s.pos.le p)) le_rfl).trans (ht x hx)

end Board
end Gauge
end Critical.Shield.Method.Vary

