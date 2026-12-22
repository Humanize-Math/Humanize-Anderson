import Critical.SpatialRestartProxy
import Critical.SpatialRestartSlotsRMS
import Critical.SeedPacking
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartAlignedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartAlignedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartAlignedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem aligned_normalized_dist {σ : ℝ} {a b : ℂ} {e : ℝ}
    (hs : 0 < σ) (h : ‖a-b‖ ≤ σ*e) : ‖‖a‖/σ-‖b‖/σ‖ ≤ e := by
  rw [←sub_div,norm_div,Real.norm_of_nonneg hs.le,div_le_iff₀ hs,Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le a b).trans (h.trans_eq (mul_comm _ _))

set_option Elab.async false in
theorem panel_slots_on {hk : k ≤ endIndex}
    (hp : d.Panel hk X) (h : d.Proximity hk X ρ ε) (q' : Seed.Cover (ρ/4))
    (hs : (ν₀).real (zone)ᶜ ≤ Real.exp (-256*c)) :
    ∃ u : Slotted W ρ ((load₀).D k X / (σ₀)) (raw)
      (ε + 4*(raw)*Real.exp (-c)) hp.read,
      ∃ e : Fin q'.n → Fin u.n, ∀ t, u.key t = e (q'.label t.2) := by
  refine ⟨⟨q'.n,q'.center,fun t => q'.label t.2,q'.meas.comp measurable_snd,
    hp.joint,hp.low,hp.high,?_⟩,id,fun _ => rfl⟩
  intro t
  let x := q'.center (q'.label t.2)
  obtain ⟨Z,hZ,hz⟩ := h t x (q'.near _)
  let μ := twins W (Metric.closedBall x ρ)
  have f : MeasurePreserving Prod.fst μ ν₀ := Twin.first _ _
  have g : MeasurePreserving Prod.snd μ ν₀ := Twin.second _ _
  have he := (h₀).safe_meas (s.scheduled d.fit d.small hk).bound
  refine Twin.direct_error f g (hp.high t) hZ he.compl hs ?_
  have eq (z : ℕ → Ω) : d.sampleEntry hk X t z =
      Reading.report (d.site hk).positive (d.current hk hk X z) t := by
    unfold sampleEntry Shot.blockEntry Reading.report current site
    rfl
  filter_upwards [hz,f.quasiMeasurePreserving.ae hp.actual,g.quasiMeasurePreserving.ae hp.actual]
    with z ha h₁ h₂ hb hc
  have hb' : z.1 ∈ (zone) := not_not.mp hb
  have hc' : z.2 ∈ (zone) := not_not.mp hc
  rw [h₁ t,h₂ t,Set.indicator_of_mem hb',Set.indicator_of_mem hc']
  have ht := ha hb' hc'
  rw [eq,eq] at ht
  exact aligned_normalized_dist (Shot.factor_pos A (r₀) w.2.1.2.1 X) ht


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cluster_count (q' : Seed.Cover (ρ/4)) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1) (x : UnitTorus)
    {R : ℝ} (hR : 0 ≤ R) {I : Type} [DecidableEq I] (e : Fin q'.n → I) :
    ∃ J : Finset I, (J.card:ℝ) ≤ (2*R+5)^4 ∧
      ∀ y, dist y x ≤ R*(ρ/4) → e (q'.label y) ∈ J := by
  classical
  let s := Finset.univ.filter (fun i => x ∈ Metric.ball (q'.center i) ((R+2)*(ρ/4)))
  have hb : (s.card:ℝ) ≤ (2*(R+2)+1)^4 := by
    have hu := q'.overlap (by positivity) hr (show 0 < R+2 by positivity) x
    simp only [Set.indicator,Finset.sum_boole] at hu
    exact hu
  refine ⟨s.image e,?_,?_⟩
  · have hh : ((s.image e).card:ℝ) ≤ s.card := by exact_mod_cast Finset.card_image_le
    exact hh.trans (hb.trans_eq (by ring))
  intro y hy
  apply Finset.mem_image_of_mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [Metric.mem_ball]
  refine (dist_triangle x y _).trans_lt ?_
  rw [dist_comm x y]
  linarith [q'.near y]

end Board
end Gauge
end Critical.Shield.Method.Vary
