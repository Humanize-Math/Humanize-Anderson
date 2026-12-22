import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relaySmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relaySmallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relaySmallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

local notation "sizeᵢ" => A^3*(rad i)

theorem relay_small (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hi : i ≤ endIndex) (hj : j < endIndex)
    (X : TangentV) (hw : w ∈ Plate β J A)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ M*Real.log N)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ)
    (hl : indices i < indices j)
    (hr : A^8*Real.sqrt (s.grid.t (indices i + 1)) ≤ size)
    (hD : 32770*(sizeᵢ) ≤ (size)/20)
    (p : Ends) (hx : dist p.2 x ≤ (size)*3/20)
    {E L : ℝ} (hh : SlotSize (d.site hi) (sizeᵢ) L E) (hH : 0 < H) :
    ∀ᵐ z ∂μ,
      z.1 ∈ (h₀).safe (indices i) → z.2 ∈ (h₀).safe (indices i) →
      ‖Reading.report (d.site hi).positive (d.current hi hj.le X z.1) p -
        Reading.report (d.site hi).positive (d.current hi hj.le X z.2) p‖ ≤
        4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
          (‖d.force hi hj.le X z.1‖+‖d.force hi hj.le X z.2‖)) := by
  obtain ⟨_,_,h₁⟩ := d.scheduled_radius h hi
  have hA := d.fit.positive.le.trans d.fit.low
  have hpi := d.fit.pos hi
  have h₂ : Real.sqrt (s.grid.t (indices i+1)) ≤ 2*(sizeᵢ) :=
    h₁.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpi.le
      (one_le_pow₀ hA)) (by norm_num))
  have h₃ : 0 ≤ (sizeᵢ) := by positivity
  have hv := d.live_reach hs h hi hj.le X
  obtain ⟨h₄,_,h₅⟩ := d.long_interior hw (d.level_open hi) hB hφ hm ha hr
  have he := d.read_twin hd h hj X hw (d.level_open hi) hl hM x (forward (r₀) w.2.1.2.1 X) hp h₄ h₅
  filter_upwards [he,hp.right.quasiMeasurePreserving.ae hv] with z hz hT hz₁ hz₂
  rw [d.current_eq,d.current_eq]
  have move (y : UnitTorus) (hy : dist y x ≤ 32769*(sizeᵢ) + (size)*3/20)
      (u : Dᵣ) (hu' : Inside (u:H₀) y (sizeᵢ)) : Inside (u:H₀) x ((size)/5) := by
    filter_upwards [hu'] with v hv'
    intro he
    apply hv'
    intro hq
    apply he
    exact (dist_triangle v y x).trans
      ((add_le_add (show dist v y ≤ (sizeᵢ) from hq) hy).trans (by linarith only [hD,h₃]))
  have hq : dist p.2 x ≤ 32769*(sizeᵢ) + (size)*3/20 := by linarith only [h₃,hx]
  refine hh.report_east _ _ _ hH ?_ ?_ ?_
  · intro hxy u h'
    apply (show s.potentialAt (indices i) w z.1 (u:H₀) = s.potentialAt (indices i) w z.2 (u:H₀) →
        (d.site hi).b.V z.1 (u:H₀) = (d.site hi).b.V z.2 (u:H₀) by
      rw [(h₀).potential,(h₀).potential]; exact fun h => h)
    apply hz.1
    rcases h' with h'|h'
    · exact move p.1 ((dist_triangle _ p.2 _).trans (add_le_add hxy hx)) u h'
    exact move p.2 hq u h'
  · intro u v _ hv'
    obtain ⟨hv,he'⟩ := hz.2 hz₁ hz₂ (v:H₀) (move p.2 hq v hv')
    unfold level at hv he'
    rw [←d.live_supplied]
    simp only [supplied,correctedJet,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,hv,he']
  · intro hxy u v hu' hv'
    rw [←inner_conj_symm]
    have he : (sizeᵢ) + Real.sqrt (s.grid.t (indices i+1)) + (sizeᵢ) < dist p.2 p.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg (s.grid.t (indices i+1))]
    rw [hT hz₂ hv' hu' he,map_zero]

theorem relay_start (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hi : i ≤ endIndex) (hj : j < endIndex)
    (hV : d.Scalable X H c) (hH : 0 < H) (hw : w ∈ Plate β J A)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ M*Real.log N)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ)
    (hl : indices i < indices j)
    (hr : A^8*Real.sqrt (s.grid.t (indices i + 1)) ≤ size)
    (hD : 32770*(sizeᵢ) ≤ (size)/20)
    (p : Ends) (hx : dist p.2 x ≤ (size)*3/20)
    {E L : ℝ} (hh : SlotSize (d.site hi) (A^3*rad i) L E) :
    let G := (h₀).safe (indices i)
    Capped (μ.restrict (G ×ˢ G)) 128
      (fun z => Reading.report (d.site hi).positive (d.current hi hj.le X z.1) p -
        Reading.report (d.site hi).positive (d.current hi hj.le X z.2) p)
      (4096*L^11*Real.sqrt E*((H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖) +
        4*(Real.exp (c*A)*H))) := by
  intro G
  let V := H+‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖
  let C := 4096*L^11*Real.sqrt E
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_one.trans hh.large) _)) (Real.sqrt_nonneg _)
  obtain ⟨Y,hY,hy⟩ := d.live_force hV hi hj.le
  let ν := μ
  have h₁ : MeasurePreserving Prod.fst ν ν₀ := hp.left
  have h₂ : MeasurePreserving Prod.snd ν ν₀ := hp.right
  have hh' : Bound ν 128 (fun _ => V) V :=
    Bound.constant (le_of_eq (Real.norm_of_nonneg (show 0 ≤ V by unfold V;positivity)))
  have ht' := (hh'.add ((hY.lift _ h₁).add (hY.lift _ h₂) (by decide)) (by decide)).scale C
  rw [Real.norm_of_nonneg hC,show 2*(Real.exp (c*A)*H)+2*(Real.exp (c*A)*H) =
    4*(Real.exp (c*A)*H) by ring] at ht'
  refine ⟨_,ht'.mono_measure Measure.restrict_le_self,?_⟩
  have hG : MeasurableSet G := (h₀).safe_meas (s.scheduled d.fit d.small hi).bound
  apply (ae_restrict_iff' (hG.prod hG)).mpr
  filter_upwards [d.relay_small hd hs h hi hj X hw hM hB hφ hm ha x hp hl hr hD p hx hh hH,
    h₁.quasiMeasurePreserving.ae hy,h₂.quasiMeasurePreserving.ae hy] with z hz hy₁ hy₂ hv
  exact (hz hv.1 hv.2).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hy₁ hy₂)) hC)

end Board
end Gauge
end Critical.Shield.Method.Vary
