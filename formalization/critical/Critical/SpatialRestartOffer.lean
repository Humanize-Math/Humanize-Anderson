import Critical.SpatialRestartMotion
import Critical.SpatialRestartOperator
import Critical.SpatialRestartTwo
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartOfferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartOfferSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartOfferBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartOfferVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

/-- The window, numeric prices, and geometry of one particular candidate
for restarting a two-point test. -/
def PulseOffer (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (x : UnitTorus)
    (ρ a b e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a b 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (level s N θ i) → d.VacantSlot hk hi z x →
      ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x, ‖d.oldPulse hk hi X z p‖ ≤
        scaling w A (r₀) X * ‖Y z‖

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem cube_inside (ha : 2 ≤ A) (hl : M*Real.log N + 1 ≤ A^2) {r : ℝ}
    (hr : 0 < r) {x : UnitTorus} {p : PT} (hp : p ∈ Shot.cube r (M*Real.log N) x) :
    dist p.1 x ≤ A^2*r ∧ dist p.2 x ≤ A^2*r := by
  have hh : 1 ≤ A^2 := by nlinarith
  obtain ⟨h₁,h₂⟩ := hp
  refine ⟨by linarith only [h₁,hr,mul_le_mul_of_nonneg_right hh hr.le],?_⟩
  refine (dist_triangle p.2 p.1 x).trans ?_
  rw [dist_comm p.2]
  linarith only [h₁,h₂,hr,mul_le_mul_of_nonneg_right hl hr.le]

theorem offer (g : LegRule q) (hk : k ≤ endIndex) (hi : i ≤ k)
    (ht : level s N θ i ≤ level s N θ k) (hres : d.ThermalReserve 256)
    (ha : 2 ≤ A) (hf : 4/β^2 ≤ Real.exp A)
    (hl : Alarm.Thermal.Slender (Real.log (rad k))) (hu : A^2*rad k ≤ 1)
    (hb : 4*(d.site (hi.trans hk)).S ≤ (d.site hk).S) (hM : M*Real.log N + 1 ≤ A^2)
    (h : d.Proximity (hi.trans hk) X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real ((h₀).safe (level s N θ i))ᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {U : ℝ} (hU : 0 ≤ U) (hv : A^2*(A^2*rad k) ≤ U*(ρ/4)) :
    let a := d.site hk
    let b := d.site (hi.trans hk)
    let v := (2*(A^2*(A^2*rad k)))^4
    let w := pulsePrice a.S b.S g.L A g.κ
    d.PulseOffer hk hi X x ρ
      (w*((2*U+5)^4 * (v*((load₀).D i X / (σ₀)))))
      (w*((2*U+5)^4 * (v*(raw))))
      (w*(v*(ε+4*(raw)*Real.exp (-c))+Real.exp (-(2*g.κ/3)*A^2)*(raw))+
        pulseLoss a.S b.S g.L A g.γ*(raw)) := by
  intro a b v₁ w₁
  have h₀' := d.fit.pos hk
  have hA := s.pos
  have h₁ := a.positive
  have h₂ := b.positive
  obtain ⟨hp⟩ := d.panel hres (hi.trans hk) X
  obtain ⟨Z,hZ,hz⟩ := d.operator_envelope hres (by decide) (hi.trans hk) X hf
  have hu' : 0 < A^2*rad k := by positivity
  have hh := d.panel_weighted hp h hρ hr hs he x (sq_pos_of_pos hA) hu' g.hκ hU hv
  have hw : 0 ≤ w₁ := by unfold w₁ pulsePrice; positivity
  have hL : 0 ≤ pulseLoss a.S b.S g.L A g.γ := by unfold pulseLoss; positivity
  have hg := hh.pulse (hZ.limit (by decide : 128 ≤ 256)) hw hL
  rw [mul_zero] at hg
  refine ⟨_,hg,?_⟩
  filter_upwards [hp.pulse_bill (hk:=hk) (hi:=hi) (L:=g.L) hu' hu g.hκ g.hγ.le,hz]
    with z he hz' hsafe hslot p hcube
  obtain ⟨hx,hy⟩ := cube_inside ha hM h₀' hcube
  have hu' := he hsafe _ hz' x p hx hy (by
    intro y hy'
    apply d.slot_pulse g hk hi ht ha hl hu hb hslot
    rcases hy' with h|h
    · exact h.symm ▸ hx
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hy)
  refine hu'.trans (mul_le_mul_of_nonneg_left ?_ (Shot.factor_pos A (r₀) w.2.1.2.1 X).le)
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) hw) le_rfl).trans
    (le_abs_self _)

end Board
end Gauge
end Critical.Shield.Method.Vary
