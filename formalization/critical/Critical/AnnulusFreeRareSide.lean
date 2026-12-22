import Critical.SpatialRestartRelayPass
import Critical.AnnulusFreeRareWire
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rareSideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance rareSideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance rareSideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

/-- Single-sample transfer of an off-diagonal estimate. -/
theorem report_outside (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hv : d.Scalable X H c)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : indices i ≤ indices k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ (h₀).safe (indices k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest (h₀) (indices i) (indices k) x (A^2*rad k) z)
    (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k)) (hb : 4*(d.site hi).S ≤ (d.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict Q) (d.current hi hj X) (d.site hi).positive Y)
    (hc : ∀ u : Ends, dist u.1 p.1 + dist u.2 p.2 < R/1000 →
      Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (d.site hi).positive (d.current hi hj X z) u)
        (quietRate a.κ R (rad k)*Y)) :
    Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (d.site hk).positive (d.current hk hj X z) p)
      (2*relayPrice a A c H (d.site hi).S (rad k) Y R) := by
  let b := d.site hi
  let a' := d.site hk
  let f := chilled a' b
  let g := d.traceEntry hi hj X (f p.1) (f p.2)
  have ht := d.fit.pos hk
  have ht₀ : a'.S = (rad k)^2 := by
    change Real.exp (- -Real.log (rad k))^2 = _
    rw [neg_neg,Real.exp_log ht]
  have hu : rad k ≤ 1 := (Real.exp_log ht).symm.trans_le hp.1
  have hb' : b.S ≤ a'.S := by unfold b a'; linarith only [hb,(d.site hi).positive]
  have τi := s.scheduled d.fit d.small hi
  have τk := s.scheduled d.fit d.small hk
  have hl := a.legs (h₀) τi.bound τk.bound τi.arc τk.arc hp hb
  simp only [Real.exp_log ht] at hl
  obtain ⟨hl₁,_⟩ := hl
  have ht' := d.relay_approx hd hs hi hk hj hv hr hβ hil p hQ hsafe hrest hu a.hD a.hγ
    a.hL a.hκ (a.shell (h₀) τk.bound τk.arc hp) hl₁ (fun {_ _} hz => by
      exact a.patch (h₀) hil τk.bound τi.arc τk.arc hp (by rw [Real.exp_log ht]; exact hz) hb')
  have hL := hrow.suppressed (x:=p.1) (y:=p.2) (F:=f p.1) (G:=f p.2)
    hc a.hκ ht hu (div_nonneg a.hL (sq_nonneg _)) (div_nonneg a.hL (sq_nonneg _))
    (.of_forall (hl₁ p.1)) (.of_forall (hl₁ p.2))
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  have he' : Capped ((ν₀).restrict Q) 128 g (legCost a.hκ a.L (rad k) b.S Y R) :=
    (scale_result b.positive he hL).mono (legCost_one b.positive ht a.hκ hrow.nonneg a.L R)
  have hh : Capped ((ν₀).restrict Q) 128
      (fun z => ((a'.S^3:ℝ):ℂ)*g z)
      (((rad k)^2)^3 * legCost a.hκ a.L (rad k) b.S Y R) := by
    rw [←ht₀]
    refine he'.weighted (pow_nonneg a'.positive.le 3) (.of_forall fun z => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a'.positive.le 3)]
  have hx := ht'.add hh (by decide)
  refine (hx.mono ?_).major (.of_forall fun z => ?_)
  · change relayPrice a A c H (d.site hi).S (rad k) Y R ≤ _
    exact le_mul_of_one_le_left hx.choose_spec.1.pos (by norm_num)
  rw [sub_add_cancel]

local notation "rr" => (M*Real.log N*rad j)
variable {d} {x : UnitTorus}

omit [IsProbabilityMeasure μ] in
theorem RelayTrack.begin_far (u : d.RelayTrack i j X μ x H c)
    (hi : i ≤ endIndex) (hj : j < endIndex)
    (hH : 0 < H) {κ Y t : ℝ} (h : d.LiveTest hi hj.le X H c t Y κ (rr))
    (p : Ends) (hx : (rr)/240 ≤ dist p.1 p.2) :
    let Q := d.shelter i j x
    Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (d.site hi).positive (d.current hi hj.le X z) p)
      (quietRate κ (rr) t * Y) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  obtain ⟨L,E,hb,hfee⟩ := h.price
  have hD := h.diameter
  have ht := d.live_single u.signal hg hi hj.le u.scale hH hb p (by
    linarith only [hD,hx,s.pos,d.fit.pos hi,show 0 < A^3*rad i by
      have := s.pos; have := d.fit.pos hi; positivity])
  have hs : Q ⊆ (h₀).safe (indices i) :=
    fun _ hz => Shot.later_safe (h₀) u.before.le hz.1
  refine (ht.mono ?_).mono_measure (Measure.restrict_mono hs le_rfl)
  have := hb.large
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ 4 by norm_num) (mul_nonneg (Real.exp_pos _).le hH.le)))
    (by positivity)).trans hfee

omit [IsProbabilityMeasure μ] in
theorem RelayTrack.step_far (u : d.RelayTrack i j X μ x H c)
    (h₁ : i ≤ l) (h₂ : l ≤ k) (h₃ : k ≤ j) (hj : j < endIndex)
    (p : Ends) (hx : NearPair x p (2*(A^2*rad j))) (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (rtime k))
    (hk : k ≤ endIndex) (hl : l ≤ endIndex)
    (hb : 4*(d.site hl).S ≤ (d.site hk).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict (d.shelter i j x))
      (d.current hl hj.le X) (d.site hl).positive Y)
    (hc : ∀ v : Ends, dist v.1 p.1 + dist v.2 p.2 < (rr)/1000 →
      Capped ((ν₀).restrict (d.shelter i j x)) 128
        (fun z => Reading.report (d.site hl).positive (d.current hl hj.le X z) v)
        (quietRate a.κ (rr) (rad k)*Y)) :
    let Q := d.shelter i j x
    Capped ((ν₀).restrict Q) 128 (fun z => Reading.report (d.site hk).positive (d.current hk hj.le X z) p)
      (2*relayPrice a A c H (d.site hl).S (rad k) Y (rr)) := by
  intro Q
  obtain ⟨_,hg⟩ := u.regime
  have h₁' := d.level_le hl h₁ hg
  have h₂' := d.level_le hk h₂ hg
  have h₃' := d.level_le hj.le h₃ hg

  have hy : ∀ y ∈ ({p.1,p.2}:Set UnitTorus), dist y x ≤ 2*(A^2*rad j) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro y (rfl|rfl)
    · exact hx.1
    exact hx.2
  refine d.report_outside u.jet u.signal hl hk hj.le u.scale u.switches u.exp_beta h₂'
    p (d.shelter_meas _ hj.le _) (fun _ hz => Shot.later_safe (h₀) h₃' hz.1)
    ?_ a hp hb hrow hc
  intro z hz y hy'
  refine d.shelter_rest hz h₁' h₃' ?_
  have h₄ : 3*(A^2*rad j) ≤ A^3*rad j := by
    rw [←mul_assoc,pow_succ' A 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [s.large] : 3 ≤ A) (sq_nonneg _)) (d.fit.pos hj.le).le
  linarith only [h₄,hy _ hy',mul_le_mul_of_nonneg_left (d.fit.site_le hg h₃ hj.le) (sq_nonneg A)]

end Board
end Gauge
end Critical.Shield.Method.Vary
