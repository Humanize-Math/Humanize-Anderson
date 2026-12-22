import PaperAlignment.PowerLensSlideGate

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactBoundarySeeds : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open scoped ENNReal
variable [HeatRatio]
variable {D γ : ℝ} {a v o i : ℕ}

def SlidingLensEarlyControl (d : Board s w N θ M) (X : TangentV) (D : ℝ) (a v o : ℕ) :=
  ∀ {i k} (hi : i ≤ endIndex) (_hk : k ≤ endIndex),
  rad k ≤ A^a*rad i →
  ∀ (y : ℝ), y ≤ -β*A → 16*A^2*rad i ≤ Real.exp y/A^20 →
    ∀ (p : PT) {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)),
      (I.card:ℝ) ≤ A^o → (∀ i ∈ I, d.SlidingGate y (S i)) →
      let e := s.scheduled d.fit d.small hi
      Bound ν₀ 128 ((⋃ i ∈ I, S i).indicator (d.shortRowEntry hσ hi X e.bound e.arc p))
        ((A^v)⁻¹*d.mildFullMajor hσ X D k)

theorem sliding_lens_early_control (uσ : σ ≤ 1/100)
    (hr : ContactReady A c γ a (v+o)) (hD : 0 ≤ D)
    (hp : d.ShortPointOrders hσ X 128 (Real.exp (c*A)*D))
    (ht : d.ShortTailOrders hσ X 128 D γ c)
    (he : d.SlidingLensSmallRates (128*((a:ℝ)+(↑(v+o):ℝ)+3)) (256*(c+4)))
    (hreg : Regime C N θ) (hn : 100 ≤ Real.log N) :
    d.SlidingLensEarlyControl hσ X D a v o := by
  intro i k hi hk hy y h₁ h₂ p ι I S hI hS e
  have hf {l} (hl : l ≤ endIndex) := d.contact_peak_finite hσ hp hl
  have hm := (d.floor_le_paperMajor hk X hD hn).trans
    (d.mild_face_full_major hσ X uσ D hk hf)
  have hd : D ≤ Real.exp A * d.mildFullMajor hσ X D k := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hm
    exact hm
  have hH := nonneg_of_mul_nonneg_right (hD.trans hd) (Real.exp_pos _)
  have hb : Bound ν₀ 128 (d.shortRowEntry hσ hi X e.bound e.arc p)
      (d.mildFullPeak hσ hi X).toReal := by
    refine ⟨ENNReal.toReal_nonneg,d.shortRow_measured hσ hi X e.bound e.arc p,?_⟩
    rw [ENNReal.ofReal_toReal (hf hi), Nat.cast_ofNat]
    exact le_iSup (fun p => eLpNorm (d.shortRowEntry hσ hi X e.bound e.arc p) 128 ν₀) p
  have hl := d.fit.pos hi
  refine d.sliding_contact_gate_old hσ hr hD hH hd hp ht hi e.bound e.arc (by unfold Critical.Budget.a; linarith only [d.radius_upper hi]) ?_ p
    (hb.mono (d.contact_adjust hσ hk hi hD hy)) he h₁ ?_ I S hI hS
  · intro l h
    rw [Real.exp_log hl]
    exact d.fit.site_le hreg h.le hi
  · rwa [Real.exp_log hl]

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactBoxSeeds : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal
variable {r κ D : ℝ} {a v o : ℕ}

variable [HeatRatio]
theorem SlidingLensEarlyControl.box {d : Board s w N θ M} (h : d.SlidingLensEarlyControl hσ X H a v o)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hyw : rad k ≤ A^a*rad i)
    (h₁ : y ≤ -β*A) (h₂ : 16*A^2*rad i ≤ Real.exp y/A^20)
    {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)) (hI : (I.card:ℝ) ≤ A^o)
    (hT : ∀ i ∈ I, d.SlidingGate y (T i))
    (hr : 0 < r) (hκ : 0 < κ) (hD : 0 ≤ D) (p : PT) :
    Bound ν₀ 128 ((⋃ i ∈ I, T i).indicator (d.briefBoxProbe hσ hi X p r κ D))
      (D*(radialCost (show 0 < κ/4 by positivity))^2*((A^v)⁻¹*d.mildFullMajor hσ X H k)) := by
  have hs : MeasurableSet (⋃ i ∈ I, T i) := by
    refine MeasurableSet.biUnion I.countable_toSet (fun i hi => ?_)
    rcases hT i hi with ⟨j,hj,ht,p,ht'⟩ | ⟨j,hj,_,i',ht'⟩
    · rw [ht']
      exact measurableSet_lt measurable_const (entry_measRatio _ _ _)
    · rw [ht']
      let g := d.room.self_of_nhds
      exact m.readMask_meas W φ g.data.i s.grid B g.data.c g.data.kinetic g.symbol
        s.rolling_good.2.1.1 j i'
  exact d.contact_box hσ hi X hs (fun q => h hi hk hyw y h₁ h₂ q I T hI hT) hr hκ hD p

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlidingContactCellSeeds : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall
variable [HeatRatio]
variable {r D γ : ℝ} {a v o : ℕ}

def SlidingLensMotionCut (d : Board s w N θ M) (X : TangentV) (H : ℝ) (a v o : ℕ) :=
  ∀ {k j} (_hk : k ≤ endIndex) (hj : j < endIndex) {y : ℝ},
    rad k ≤ Real.exp y → Real.exp y ≤ A^a*rad j → y ≤ -β*A →
    ∀ {r : ℝ}, 0 < r → r ≤ Real.exp y →
      2*r + motionWindow M N θ * rad j ≤ Real.exp y/A^20 →
    ∀ (b : Seed.Cover r) (l : Fin b.n) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
       (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.SlidingGate y (T l)) →
       Bound ν₀ 128 ((⋃ l ∈ I, T l).indicator (fun z => crudeCell b l (d.annularVelocity hj X z)))
         ((A^v)⁻¹*d.mildFullMajor hσ X H k)

theorem sliding_lens_motion_cut (uσ : σ ≤ 1/100)
    (hreg : Regime C N θ) (hn : 100 ≤ Real.log N) (hl : Real.log N ≤ N^(θ/2))
    (hr : ContactReady A c γ (3*a+8) (v+o)) (hH : 0 ≤ H)
    (hg : 0 < w.2.1.2.1) (hg' : 1 ≤ A*w.2.1.2.1)
    (hp : d.ShortPointOrders hσ X 128 (Real.exp (c*A)*H))
    (hc : d.AllCellOrders X 128 (Real.exp (c*A)*H))
    (hm : ∀ {j} (hj : j < endIndex), d.MotionPaid hj X (A^6*H))
    (he : d.SlidingLensSmallRates (128*((↑(3*a+8):ℝ)+(↑(v+o):ℝ)+3)) (256*(c+4))) :
    d.SlidingLensMotionCut hσ X H a v o := by
  intro k j hk hj y hs hu hy r hr₀ hr' hw b l ι I T hI hT
  let V (z : ℕ → Ω) := crudeCell b l (d.annularVelocity hj X z)
  have heq : ∀ᵐ z ∂Twin.law ν₀ (rawInfo W (Metric.closedBall (b.center l) (Real.exp y/A^20))).le,
      V z.1 = V z.2 := by
    filter_upwards [d.earlier_velocity_inner b hj X hreg d.fit.power hl (b.center l)
      (by norm_num : (2:ℝ) ≤ 2) hr₀ hw] with z hz
    exact hz l (by rw [dist_self]; positivity)
  have h₁ := (hm hj hr₀ b l).mono
    (d.lens_cell_price hσ uσ hj hk hH hs hu hr₀ hr' hg hg' hp)
  have h₂ : Bound ν₀ 256 V (Real.exp (c*A)*H) := cell_order_256 (hc hj b l)
  have hQ := d.contact_q_positive hσ hk X hH hn
  have hv : 0 ≤ Real.exp (-3*A)*H := mul_nonneg (Real.exp_pos _).le hH
  have h₃ := h₁.mono (le_add_of_nonneg_right hv)
  have h₄ := h₂.mono (le_add_of_nonneg_right hv)
  refine contact_union I T s.pos hQ.1 hI h₁.measured ?_
  intro i hi
  obtain ⟨hS,hgo⟩ := he y hy (hT i hi)
  have h₅ := contact_twin_condition _ s.pos hS (hgo (b.center l) _ le_rfl) heq h₃ h₄
  exact ⟨hS,h₅.mono ((le_add_of_nonneg_right hv).trans (hr hQ.1 hH hQ.2).2)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

