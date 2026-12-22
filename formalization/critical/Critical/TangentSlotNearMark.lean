import Critical.TangentSlotPulseShot
import Critical.TangentSlotPulseBroad
import Critical.TangentSlotPulsePlate
import Critical.TangentSlotNearFee
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearMarkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearMarkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearMarkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


variable {γ t : ℝ} {D : ℕ}


variable {c' χ price : ℝ}

theorem pulse_limited (hs : d.DecisionSignals) (hd : DecisionJets W φ m B)
    (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : PT) (hg : d.ThermalRadii hk i l D (pulseRadius s l ((h₀).contact hl.le ht).S))
    (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg ((h₀).contact hl.le ht) z x A L γ)
    (hY : Bound ν₀ 128 (fun z => scaling w A (r₀) X * d.hitSum hk X i D p.2 z)
      (A^o*H))
    (hV : d.Scalable X H c)
    (hU : ∀ z, ‖(h₀).jointRate (π₀) l z‖ ≤ Real.exp (c'*A))
    {E : Set (ℕ → Ω)} (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*(2*(price+16)*A)))
    {Z : ℝ} (hZ₀ : 0 ≤ Z)
    (ha : ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l), z ∉ E →
      let a := (h₀).contact hl.le ht
      ‖d.pulseLine a l z p‖ ≤ Z/a.S^3)
    (hv : d.FrozenHigh X 256 (scaling w A (r₀) X) price) (hprice : 0 ≤ price)
    (hw : (scaling w A (r₀) X) ≤ Real.exp (13*A)*H)
    (hc : c*A ≤ γ*A^2) (hc' : c'*A ≤ γ*A^2) (hH : 0 ≤ H) :
    let a := (h₀).contact hl.le ht
    Capped ((ν₀).restrict ((h₀).safe l)) 128
      (pulseChange a 0 (d.changeResponse X (hi.trans hk) hk l) p)
      ((Z+11*L^2)*A^o*H/a.S^3) := by
  intro a
  obtain ⟨_,hs',hn'⟩ := hd (h₀) hl.le
  have hu : a.S ≤ 1 := (h₀).observation_time hl.le ht
  have hy : ∀ᵐ z ∂ν₀, 0 ≤ scaling w A (r₀) X*d.hitSum hk X i D p.2 z := by
    filter_upwards [d.slice_bound hk X i D p.2] with z hz
    exact mul_nonneg (Shot.factor_pos _ _ _ _).le ((norm_nonneg _).trans hz)
  have hS := a.positive
  have hfee : 0 ≤ Z/a.S^3 := by positivity
  obtain ⟨Y,hZ,hz⟩ := d.pulse_broad hs hv (hi.trans hk) hk hl (by linarith only [s.large])
    hprice hw a p hL hp
  have hx : 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) := by positivity
  refine (pulse_moment hY (hV.change128 (hi.trans hk) hk hl.le) hm he hy ?_
    hZ hz hfee hx (Real.exp_pos (c'*A)).le (sq_nonneg _)).mono
    (pulse_order (by linarith only [s.large]) hS hu hH hprice o hc hc')
  filter_upwards [ha,ae_restrict_of_ae hy,ae_restrict_of_ae
    (d.pulse_silent hk X hi hl.le ht hn p hg hγ hL hp),
    ae_restrict_mem ((h₀).safe_meas hl.le)] with z hz hy' hh ht' he'
  have hg' := hz he'
  rw [← hs'] at ht'
  exact (hh ((h₀).frozenSafe_good ht') (hn' _ z)).trans (add_le_add (mul_le_mul_of_nonneg_right hg' hy')
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU z) hy')) hx))

end Board
end Gauge
end Critical.Shield.Method.Vary

