import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayQuiet
import Critical.SpatialRestartRelaySmall
import Critical.SpatialRestartRelayMix
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance relayTrackSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayTrackBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

local notation "rr" => (M*Real.log N*rad j)
structure RelayTrack (i j : ℕ) (X : TangentV) (μ : Measure (Z₀ × Z₀))
    (x : UnitTorus) (H c : ℝ) : Prop where
  jet : DecisionJets W φ m B
  signal : d.DecisionSignals
  regime : ∃ C : ℝ, Regime C N θ
  plate : ∃ J : ℝ, w ∈ Plate β J A
  scale : d.Scalable X H c
  switches : ReadySwitch s
  exp_beta : 1/β ≤ Real.exp A
  width : 2+2*φ.radius+2*m.d.φ.radius ≤ M*Real.log N
  upper : 15*(M*Real.log N) ≤ A^3
  box : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2
  mollifier : 2*φ.radius ≤ A
  cutoff : m.d.φ.radius ≤ A
  dependency : m.dependency ≤ A
  paired : SharedPrefix W (level s N θ j) (testing (15*(M*Real.log N)*rad j) x) μ
  before : indices i < indices j
  room : A^8*Real.sqrt (s.grid.t (indices i + 1)) ≤ 15*(M*Real.log N)*rad j

def NearPair (x : UnitTorus) (p : Ends) (B : ℝ) : Prop :=
  dist p.1 x ≤ B ∧ dist p.2 x ≤ B

variable {d} {x : UnitTorus}
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem NearPair.extend {p u : Ends} (h : NearPair x p L)
    (hu : dist u.1 p.1 + dist u.2 p.2 < R/1000) :
    NearPair x u (L+R/1000) := by
  constructor
  · exact (dist_triangle u.1 p.1 x).trans
      (by linarith only [hu,h.1,dist_nonneg (x:=u.2) (y:=p.2)])
  exact (dist_triangle u.2 p.2 x).trans
    (by linarith only [hu,h.2,dist_nonneg (x:=u.1) (y:=p.1)])

theorem RelayTrack.beginning (u : d.RelayTrack i j X μ x H c)
    (hi : i ≤ endIndex) (hj : j < endIndex)
    (hH : 0 < H) {κ Y t : ℝ} (h : d.LiveTest hi hj.le X H c t Y κ (rr))
    (p : Ends) (hx : dist p.2 x ≤ 2*(rr)) :
    let Q := d.shelter i j x
    Capped (μ.restrict (Q ×ˢ Q)) 128 (d.reportDelta hi hj.le X p)
      (quietRate κ (rr) t * Y) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  obtain ⟨_,hw⟩ := u.plate
  obtain ⟨L,E,hb,hfee⟩ := h.price
  have hD := h.diameter
  have hv : 0 ≤ A^3*rad i := by have := s.pos; have := d.fit.pos hi; positivity
  have ht := d.relay_start u.jet u.signal hg hi hj u.scale hH hw
    u.width u.box u.mollifier u.cutoff u.dependency x u.paired u.before u.room
    (by linarith only [hD,hv]) p
    (by linarith only [hD,hv,hx]) hb
  have hs : Q ⊆ (h₀).safe (indices i) :=
    fun _ hz => Shot.later_safe (h₀) u.before.le hz.1
  exact (ht.mono hfee).mono_measure (Measure.restrict_mono (Set.prod_mono hs hs) le_rfl)

theorem RelayTrack.step (u : d.RelayTrack i j X μ x H c)
    (h₁ : i ≤ l) (h₂ : l ≤ k) (h₃ : k ≤ j) (hj : j < endIndex)
    (p : Ends) (hx : NearPair x p (2*(rr))) (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k))
    (hk : k ≤ endIndex) (hl : l ≤ endIndex)
    (hb : 4*(d.site hl).S ≤ (d.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict (d.shelter i j x))
      (d.current hl hj.le X) (d.site hl).positive Y)
    (hc : ∀ v : Ends, dist v.1 p.1 + dist v.2 p.2 < (rr)/1000 →
      Capped (μ.restrict (d.shelter i j x ×ˢ d.shelter i j x)) 128 (d.reportDelta hl hj.le X v)
        (quietRate a.κ (rr) (rad k)*Y)) :
    let Q := d.shelter i j x
    Capped (μ.restrict (Q ×ˢ Q)) 128 (d.reportDelta hk hj.le X p)
      (2*relayPrice a A c H (d.site hl).S (rad k) Y (rr)) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  obtain ⟨_,hw⟩ := u.plate
  have h₁' := d.level_le hl h₁ hg
  have h₂' := d.level_le hk h₂ hg
  have h₃' := d.level_le hj.le h₃ hg
  have hv := d.fit.pos hj.le
  have hsize := mul_le_mul_of_nonneg_right u.upper hv.le
  have hn' : 0 ≤ rr := by
    have hu : 0 ≤ M*Real.log N := by linarith only [u.width,φ.radius_nonneg,m.d.φ.radius_nonneg]
    exact mul_nonneg hu hv.le
  have he := d.relay_potential u.jet u.signal hg hj hw u.width u.box u.mollifier u.cutoff
    u.dependency x u.paired u.before u.room (by linarith only [hsize,hn'])
    (h₁'.trans h₂') h₃'
  have hy : ∀ y ∈ ({p.1,p.2}:Set UnitTorus), dist y x ≤ 2*(rr) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro y (rfl|rfl)
    · exact hx.1
    exact hx.2
  refine d.relay_mix u.jet u.signal hl hk hj.le u.scale u.switches u.exp_beta h₂'
    p (d.shelter_meas _ hj.le _) (fun _ hz => Shot.later_safe (h₀) h₃' hz.1)
    ?_ u.paired.left u.paired.right ?_ hn' a hp hb hrow hc
  · intro z hz y hy'
    refine d.shelter_rest hz h₁' h₃' ?_
    have h₄ : 2*(A^2*rad k) ≤ A^3*rad j := by
      rw [←mul_assoc,pow_succ' A 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (by linarith only [s.large] : 2 ≤ A) (sq_nonneg _))
        (d.fit.site_le hg h₃ hj.le) (d.fit.pos hk).le (by have := s.pos;positivity)
    linarith only [h₄,hy _ hy',hsize,hn']
  rw [show (size)/15 = (rr) by ring] at he
  exact he.mono fun _ hz y hy' => hz y (hy y hy')

end Board
end Gauge
end Critical.Shield.Method.Vary
