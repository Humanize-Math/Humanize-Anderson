import Critical.AnnulusBallTicket
import Critical.TransitCloudClosed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallListFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Tickets (hk : k ≤ endIndex) (X : TangentV) (l f n a : ℕ) (u H : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ i, i < l → ∀ hi : i < level s N θ k, A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
    s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
    d.Ahead hk X hi l a (order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))) u H E ∧
    d.History hk X i l a (order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))) u H E

theorem alternate (hk : k ≤ endIndex) (hl : l < level s N θ k) (ho : d.complete X)
    (hf : 1 ≤ f) (ht : A^(window)*s.grid.t 0 ≤ t₀)
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : PreparedWindow s (window) n b K η C ε D κ o)
    (ha : s.Account (Real.exp (2*A))) (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A))
    (hh : d.Higher X 256 H c) (hs : MeasurableSet E)
    (hbad : (h₀).cloud (level s N θ k) n (window) ⊆ E)
    (hd : (h₀).Discount l a (order (window) (raise)) u)
    (hdata : d.Tickets hk X l f n a u H E) :
    Guard (d.pointLaw k) (touching)
      (fun z x => d.sensor (X:=X) hk l z x - A^(raise)*‖X.2.2.2‖)
      (((2*n+1 : ℕ):ℝ)*loss (window) (raise) (order (window) (raise)) A c η H) := by
  obtain ⟨pick,hi,hbnd,hch⟩ := d.choices hk hl ho hf ht he hb hp
  have hh' := fun r => hdata (pick r) (hi r) ((hi r).trans hl) (hbnd r).1 (hbnd r).2
  choose Z hZ hg using fun r => d.ticket hk ((hi r).trans hl) (raise) η ha hm hh hs hd
    (hh' r).1 (hh' r).2 (hbnd r).2
  obtain ⟨Y,hY,hy,hb',hc,hm'⟩ := Guard.choose hg
  rw [Fintype.card_fin] at hc
  refine ⟨Y,hY,hy,hb',hc,?_⟩
  filter_upwards [hch,ae_all_iff.mpr hZ,hm'] with z hz hz' hzx
  intro x hx
  obtain ⟨r,hr⟩ := hz (not_not.mp (fun h => hx.2 (hbad h))) x
  have hu := hr (Z r z) (fun t ht => hz' r t ((Finset.mem_Icc.mp ht).2.trans hl.le))
  rw [add_assoc] at hu
  exact (sub_le_iff_le_add'.mpr hu).trans (hzx x hx r)

end Board
end Gauge
end Critical.Shield.Method.Vary

