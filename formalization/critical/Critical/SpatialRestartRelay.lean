import Critical.SpatialRestartOff
import Critical.SpatialRestartScore
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartRelayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
set_option Elab.async false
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

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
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




local instance spatialRestartRelaySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartRelayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartRelayVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing

def shifted {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (z : ℕ → Ω) :=
  Shot.sandwich b.face z ((forward (r₀) w.2.1.2.1) X).2.1
    (d.supplied X (hi.trans hk) b.cut z)

def Marked {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (x : UnitTorus) (ρ a₁ a₂ e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a₁ a₂ 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → d.DeepVacant hk hi z x →
      ∀ p ∈ probeWindow x (256*(Rk)),
        ‖Reading.report b.face.positive (b.shifted X z) p‖ ≤
          scaling w A (r₀) X * ‖Y z‖ +
          ‖Reading.jump b.face z (d.supplied X (hi.trans hk) b.cut z -
            d.force (hi.trans hk) (hi.trans hk) X z) p‖

theorem relay {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) (g : LegRule q)
    (hres : d.ThermalReserve 256)
    (ha : 2 ≤ A) (hf : 4/β^2 ≤ Real.exp A)
    (hl : Alarm.Thermal.Slender (Real.log (rad k))) (hu : 256*(Rk) ≤ 1)
    (h : d.Proximity (hi.trans hk) X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real ((h₀).safe (ind i))ᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {U : ℝ} (hU : 0 ≤ U) (hv : A^2*(256*(Rk)) ≤ U*(ρ/4)) :
    let t := (256*rad k)^2
    let a := d.site (hi.trans hk)
    let v := (2*(A^2*(256*(Rk))))^4
    let L := Real.exp (g.κ/12)*g.L
    let w := pulsePrice t a.S L A (g.κ/12)
    b.Marked X x ρ
      (w*((2*U+5)^4 * (v*((load₀).D i X / (σ₀)))))
      (w*((2*U+5)^4 * (v*(raw))))
      (w*(v*(ε+4*(raw)*Real.exp (-c))+Real.exp (-(2*(g.κ/12)/3)*A^2)*(raw))+
        pulseLoss t a.S L A g.γ*(raw)) := by
  intro t a v L w₁
  have h₀' := d.fit.pos hk
  have hA := s.pos
  have h₂ := a.positive
  have hκ : 0 < g.κ/12 := by have := g.hκ; positivity
  obtain ⟨hp⟩ := d.panel hres (hi.trans hk) X
  obtain ⟨Z,hZ,hz⟩ := d.operator_envelope hres (by decide) (hi.trans hk) X hf
  have hu' : 0 < 256*(Rk) := by positivity
  have hh := d.panel_weighted hp h hρ hr hs he x (sq_pos_of_pos hA) hu' hκ hU hv
  have hw : 0 ≤ w₁ := by unfold w₁ pulsePrice t; positivity
  have hL : 0 ≤ pulseLoss t a.S L A g.γ := by unfold pulseLoss t; positivity
  have hg := hh.pulse (hZ.limit (by decide : 128 ≤ 256)) hw hL
  rw [mul_zero] at hg
  refine ⟨_,hg,?_⟩
  have hface : b.face.S ≤ t := by
    rw [b.face_time]
    exact ((s.grid.increasing b.recent (d.restart_level_open hk).le).trans (d.restart_front hk).1).trans
      (pow_le_pow_left₀ h₀'.le (le_mul_of_one_le_left h₀'.le (by norm_num : (1:ℝ) ≤ 256)) 2)
  have heq : b.face.b.ref.D = a.b.ref.D := b.face.principal.trans a.principal.symm
  filter_upwards [hp.relay_bill b.face (d.supplied X (hi.trans hk) b.cut) heq hface
      (L:=L) hu' hu hκ g.hγ.le,hz] with z hq hz' hsafe hslot p hcube
  have h₁ := Metric.mem_ball.mp hcube.1
  have h₂ := Metric.mem_ball.mp hcube.2
  have hsafe' := restart_safer (h₀) (b.old.trans b.recent).le hsafe
  have hmain := hq hsafe' _ hz' x p h₁.le h₂.le (by
    intro y hy'
    apply b.pulse g ha hl hu hslot
    rcases hy' with h|h
    · exact h.symm ▸ h₁.le
    · exact (Set.mem_singleton_iff.mp h).symm ▸ h₂.le)
  refine hmain.trans (add_le_add (mul_le_mul_of_nonneg_left ?_
    (Shot.factor_pos A (r₀) w.2.1.2.1 X).le) le_rfl)
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) hw) le_rfl).trans
    (le_abs_self _)

end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
