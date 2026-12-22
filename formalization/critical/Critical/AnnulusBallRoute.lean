import Critical.AnnulusBallList
import Critical.AnnulusBallDrift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem price_slope (hk : k ≤ endIndex) (hl : l < level s N θ k) (ho : d.complete X)
    (hf : 1 ≤ f) (ht : A^(window)*s.grid.t 0 ≤ t₀)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : PreparedWindow s (window) n b K η C ε D κ o)
    (ha : s.Account (Real.exp (2*A))) (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A))
    (hh : d.Higher X 256 H c) (hs : MeasurableSet E)
    (hbad : (h₀).cloud (level s N θ k) n (window) ⊆ E)
    (hd : (h₀).Discount l a (order (window) (raise)) u)
    (hdata : d.Tickets hk X l f n a u H E)
    (hexc : (ν₀).real E ≤ Real.exp (-256*((c+11)*A)))
    (hsum : (((2*n+1 : ℕ):ℝ)*loss (window) (raise) (order (window) (raise)) A c η H) ≤
      (A^32)⁻¹*H)
    (hpay : ∀ y, Bound ν₀ 128 (((h₀).touch l y).indicator
      (fun _ => A^(raise)*‖X.2.2.2‖)) ((A^32)⁻¹*driftSource A γ X)) :
    d.SensorPrice X k l (H + driftSource A γ X) c := by
  have hp₁ := (d.alternate hk hl ho hf ht he hb hp ha hm hh hs hbad hd hdata).mono hsum
  let T := A^(raise)*‖X.2.2.2‖
  have hp₂ : Guard (d.pointLaw k) ((h₀).touch l) (fun _ _ => T) ((A^32)⁻¹*driftSource A γ X) :=
    Guard.paid ((h₀).touch_measurable l) measurable_const
      (fun _ _ => mul_nonneg (pow_nonneg s.pos.le _) (norm_nonneg _))
      (fun _ => ⟨T,fun _ => le_rfl⟩) (fun y => (hpay y).mono_measure Measure.restrict_le_self)
  have hp₃ : Guard (d.pointLaw k) (touching) (fun _ _ => T) ((A^32)⁻¹*driftSource A γ X) := by
    obtain ⟨Y,hY,hy,h₁,h₂,h₃⟩ := hp₂
    exact ⟨Y,hY,hy,h₁,h₂,h₃.mono fun _ hz x hx => hz x hx.1⟩
  obtain ⟨Y,hY,hy,h₁,h₂,h₃⟩ := hp₁.add hp₃
  refine ⟨E,hs,hexc,Y,hY,hy,h₁,fun x => (h₂ x).mono (by rw [mul_add]),?_⟩
  filter_upwards [h₃] with z hz
  intro hz' _ x y h₄ h₅
  have h₆ := hz y ⟨(h₀).touched l z x y h₄ h₅,hz'⟩
  change d.sensor (X:=X) hk l z y - T + T ≤ _ at h₆
  rwa [sub_add_cancel] at h₆

end Board
end Gauge
end Critical.Shield.Method.Vary

