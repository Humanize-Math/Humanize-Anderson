import PaperAlignment.PowerLensContactPrefix
import PaperAlignment.PowerLensMildMotion

/-! Exact order 128 for the true row after subtracting just the recent motions. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactRemainder : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot.Backheat Room Shot.Thermal Alarm.OffBall Alarm.Selection
variable {r κ D : ℝ} {a v o : ℕ}


section
variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}


variable {G : ℝ} {D₀ D₁ : Set (ℕ → Ω)} {n : ℕ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ}
  {b : EarlierDrift} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "n₀" => (⌊A⌋₊:ℝ)


variable {E : Set (ℕ → Ω)}

def RecentVelocity (d : Board s w N θ M) (e : s.Shot y) (l : ℕ)
    (X : TangentV) (u : PT) (z : ℕ → Ω) :=
  ∑ j ∈ motionEnd N A θ y l, d.mildReport e hσ j X u z

def BeforeRecent (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (k : ℕ) (e : s.Shot y) (C : ℝ) (v o : ℕ) (D₀ D₁ E : Set (ℕ → Ω)) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
    let μ := (ν₀).restrict ((d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) ∩ (⋃ l ∈ I, T l))
    ∃ V : (ℕ → Ω) → ℝ,
      Bound μ 128 V (C*((A^v)⁻¹*d.mildFullMajor hσ X H k)) ∧
      ∀ᵐ z ∂μ, z ∈ d.good → z ∉ D₀ → z ∉ D₁ →
        ∀ {l : ℕ} (_h : k ≤ l) (hl : l ≤ endIndex),
          ‖d.shortRowEntry hσ hl X e.bound e.arc u z - d.RecentVelocity hσ e l X u z‖ ≤ V z

theorem before_recent (e : s.Shot y) (hk : k < endIndex)
    (hreg : Regime G N θ) (hl : 2/θ ≤ Real.log N) (hs : rad k ≤ Real.exp y)
    (hA : 256 ≤ A) (hZ : 30 ≤ Z) (hk' : 0 < κ)
    (hQ : 0 ≤ d.mildFullMajor hσ X H k)
    (hc : d.BriefChangesAt e hσ hk X)
    (hp : d.EarlierPaid hσ X H hk e Z C n v o D₀ D₁)
    (hE : MeasurableSet E)
    (hm : ∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)), (∀ l ∈ I, d.ScaleGate y (T l)) →
            MeasurableSet (⋃ l ∈ I, T l))
    (ha : d.LensMotionObserved hσ X H (dep) (v+1) o e κ
      ((h₀).safe (s.grid.firstFace y) ∩ Eᶜ)) :
    d.BeforeRecent hσ X H k e (C+1) v o D₀ D₁ E := by
  intro u ι I T hI hT μ
  obtain ⟨B,hB,hB'⟩ := hp u I T hI hT
  obtain ⟨V,hV,hV'⟩ := d.motion_front_bound hσ hreg hk.le hs hl hk' hQ ha I T hI hT (hm I T hT) u
  have hμ : μ ≤ ν₀ := Measure.restrict_le_self
  refine ⟨_,((hB.mono_measure hμ).add hV (by decide)).mono ?_,?_⟩
  · rw [add_mul,one_mul]
  have h₀' := ((h₀).safe_meas e.bound).inter hE.compl
  filter_upwards [ae_mono hμ hB',hV',ae_mono hμ (d.short_entry_restart e hσ X),
    ae_mono hμ hc,ae_restrict_mem (μ:=ν₀) (h₀'.inter (hm I T hT))]
    with z h₁ h₂ h₃ h₄ hz hgood hd₀ hd₁ l hkl hlu
  obtain ⟨j,hb,hu,hp⟩ := h₁ hgood hd₀ hd₁ hz.2
  let i := candidate θ (chosenPower Z) k j
  have hi : i ≤ k := candidate_le j.val
  have ha := s.pos
  have hn : 0 < (n₀) := by linarith only [hA,Nat.lt_floor_add_one A]
  have hstart : Real.exp y ≤ A^(dep)*rad i := by
    refine ((div_le_iff₀ (by positivity : 0 < (n₀)^(dep))).mp hb).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le (Nat.floor_le ha.le) _)
      (d.fit.pos (hi.trans hk.le)).le
  have hend := contact_motion_gap hA hZ (d.fit.pos (hi.trans hk.le)).le hu
  have hsum := motion_partition_at d.fit hreg (hi.trans hkl) hlu hend
    (fun j => d.mildReport e hσ j X u z)
  have he := h₃ i l (hi.trans hkl) hlu u
  rw [h₄ hgood hz.1.1 i hi u] at he
  change _ = d.shortPointOld e hσ (hi.trans hk.le) X z u -
    d.shortJumpEdge e hσ (hi.trans hk.le) X z u +
      ∑ j ∈ Finset.Ico i l, d.mildReport e hσ j X u z at he
  rw [he,hsum,←add_assoc,RecentVelocity,add_sub_cancel_right]
  exact (norm_add_le _ _).trans (add_le_add hp (h₂ i l hlu hstart))

end


end Board
end Gauge
end Critical.Shield.Method.Vary
end
