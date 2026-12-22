import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayQuietFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayQuietSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayQuietBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

local notation "left₀" => (indices i)
local notation "right₀" => (indices j)
local notation "slot" => ((size)/15)

def shelter (i j : ℕ) (x : UnitTorus) :=
  (h₀).safe (indices j) ∩ {z | Rest (h₀) (indices i) (indices j) x (A^3*rad j) z}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shelter_meas (i : ℕ) (hj : j ≤ endIndex) (x : UnitTorus) :
    MeasurableSet (d.shelter i j x) :=
  ((h₀).safe_meas (s.scheduled d.fit d.small hj).bound).inter (rest_event _ _ _ _ _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shelter_rest {x : UnitTorus} {z : Z₀}
    (hz : z ∈ d.shelter i j x) (hi : indices i ≤ l) (hk : indices k ≤ indices j)
    {r : ℝ} {a : UnitTorus} (ha : r + dist a x ≤ A^3*rad j) :
    Rest (h₀) l (indices k) a r z := by
  have hh := (Rest.shift hz.2 ha).inside hi le_rfl
  intro b hb
  exact hh b (Finset.mem_Ico.mpr
    ⟨(Finset.mem_Ico.mp hb).1,(Finset.mem_Ico.mp hb).2.trans_le hk⟩)

theorem relay_potential (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (h : Regime C N θ) (hj : j < endIndex)
    (hw : w ∈ Plate β J A)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ M*Real.log N)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ)
    (hl : indices i < indices j)
    (hr : A^8*Real.sqrt (s.grid.t (indices i + 1)) ≤ size)
    (hD : (size)/5 ≤ A^3*rad j)
    (hik : indices i ≤ indices k) (hkj : indices k ≤ indices j) :
    let Q := d.shelter i j x
    ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), ∀ y, dist y x ≤ 2*(slot) →
      ∀ v : UnitTorusDomain, Screen.Supported v (testing ((slot)/5) y) →
        s.potentialAt (indices k) w z.1 (v:H₀) = s.potentialAt (indices k) w z.2 (v:H₀) := by
  intro Q
  have hv := d.level_open hj.le
  obtain ⟨h₄,_,h₅⟩ := d.long_interior hw (hl.trans hv) hB hφ hm ha hr
  have he := d.read_twin hd h hj 0 hw (hl.trans hv) hl hM x 0 hp h₄ h₅
  have hq := d.near_quiet hd hs hik (hkj.trans hv.le) hj.le 0 x ((size)/5)
  have hsafe : (h₀).safe (indices j) ⊆ (h₀).safe (indices k) := Shot.later_safe (h₀) hkj
  have hQ : MeasurableSet Q := d.shelter_meas _ hj.le _
  have hpos := d.fit.pos hj.le
  have hn : 0 ≤ size := by
    have hu : 0 ≤ M*Real.log N := by linarith only [hM,φ.radius_nonneg,m.d.φ.radius_nonneg]
    exact mul_nonneg (mul_nonneg (by norm_num) hu) hpos.le
  filter_upwards [ae_restrict_mem (hQ.prod hQ), ae_restrict_of_ae he,
    ae_restrict_of_ae (hp.left.quasiMeasurePreserving.ae hq),
    ae_restrict_of_ae (hp.right.quasiMeasurePreserving.ae hq)] with z hz ht ht₁ ht₂
  intro y hy v hs'
  have hu : Screen.Supported v (testing ((size)/5) x) := by
    filter_upwards [hs'] with a ha
    intro he'
    apply ha
    intro hl'
    apply he'
    exact (dist_triangle a y x).trans
      ((add_le_add (show dist a y ≤ (slot)/5 from hl') hy).trans (by linarith only [hn]))
  obtain ⟨he₁,_⟩ := ht₁ (hsafe hz.1.1) (d.shelter_rest hz.1 le_rfl hkj
    (by rw [dist_self,add_zero]; exact hD)) v hu
  obtain ⟨he₂,_⟩ := ht₂ (hsafe hz.2.1) (d.shelter_rest hz.2 le_rfl hkj
    (by rw [dist_self,add_zero]; exact hD)) v hu
  exact he₁.trans ((ht.1 _ hu).trans he₂.symm)

end Board
end Gauge
end Critical.Shield.Method.Vary
