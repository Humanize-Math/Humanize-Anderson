import PaperAlignment.PowerLensContactRange
import PaperAlignment.PowerLensMildUnified

/-! The 128th moment survives thermal observation on an old separated scale.
    The estimate retains the spatial exponential in the two kernel coordinates. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactObserve : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {G κ : ℝ} {E : Set (ℕ → Ω)}

theorem contact_stretch (hreg : Regime C N θ) (hw : 2*(16*|M|+2) ≤ N)
    (hn : 64 ≤ N) (ha : N ≤ A) (hr : 0 < r)
    (hs : A^23*r ≤ Real.exp y) :
    r ≤ Real.exp y ∧ 2*r + motionWindow M N θ*r ≤ Real.exp y/A^20 := by
  have ha' : 1 ≤ A := by linarith
  have hn' : 1 ≤ N := by linarith
  have hb : N^(θ/2) ≤ N := by
    refine (Real.rpow_le_rpow_of_exponent_le hn' (show θ/2 ≤ 1 by linarith only [hreg.short])).trans ?_
    rw [Real.rpow_one]
  have hw' : motionWindow M N θ ≤ A*A :=
    mul_le_mul (hw.trans ha) (hb.trans ha) (by positivity) (by linarith)
  have he : 2 + motionWindow M N θ ≤ A^3 := by
    have hc : 2 ≤ A := by linarith
    have hd := mul_le_mul_of_nonneg_right hc (sq_nonneg A)
    nlinarith only [hc,hw',hd]
  refine ⟨le_trans (le_mul_of_one_le_left hr.le (one_le_pow₀ ha')) hs,?_⟩
  rw [←add_mul]
  have ha'' : 0 < A := by linarith
  refine (le_div_iff₀ (by positivity)).mpr ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hr.le) (by positivity)).trans ?_
  convert hs using 1
  ring

theorem contact_thermal_power (hA : 0 < A) (hk : packing (κ/2) ≤ A)
    (hg : 0 ≤ G) (hg' : G ≤ A) (hD : 0 ≤ D) (v : ℕ) (u : ℝ) :
    ((G*Real.exp u) * (packing (κ/2) * ((A^(v+2))⁻¹ * D))) ≤
      Real.exp u * ((A^v)⁻¹*D) := by
  have hp := packing_nonneg (κ/2)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hg' (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

def LensMotionObserved (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (a v o : ℕ) (e : s.Shot y) (κ : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ {k j} (_hk : k ≤ endIndex) (hj : j < endIndex),
    rad k ≤ Real.exp y → Real.exp y ≤ A^a*rad j → A^23*rad j ≤ Real.exp y →
    ∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
       (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
       MeasurableSet (⋃ l ∈ I, T l) →
       ∀ u : PT, Capped ((ν₀).restrict (E ∩ (⋃ l ∈ I, T l))) 128
         (fun z => Reading.shortReport (d.point e).positive hσ (d.pointMotion e j X z) u)
         (Real.exp (-κ*(dist u.1 u.2/Real.exp y))*((A^v)⁻¹*d.mildFullMajor hσ X H k))

theorem lens_motion_observed (e : s.Shot y)
    (hreg : Regime C N θ) (hw : 2*(16*|M|+2) ≤ N) (hn : 64 ≤ N)
    (hy : y ≤ -β*A) (hu : Real.exp y ≤ 1)
    (hk : 0 < κ) (hk' : packing (κ/2) ≤ A) (hg : 0 ≤ G) (hg' : G ≤ A)
    (hE : MeasurableSet E) (ha : d.MildMotionGradient e hσ E κ G)
    (hc : d.LensMotionCut hσ X H a (v+2+(2*a+1)) o) :
    d.LensMotionObserved hσ X H a v o e κ E := by
  intro k j hk₁ hj hs ht hd ι I T hI hT hS u
  let S := ⋃ l ∈ I, T l
  obtain ⟨b⟩ := Seed.cover (d.fit.pos hj.le)
  obtain ⟨c⟩ := Seed.cover (Real.exp_pos y)
  obtain ⟨hr,hw'⟩ := contact_stretch hreg hw hn d.fit.low (d.fit.pos hj.le) hd
  have hf := fun l => hc hk₁ hj hs ht hy (d.fit.pos hj.le) hr hw' b l I T hI hT
  have hm := fun l => contact_masked_cover b hS c l
    ((by linarith only [hn] : (49:ℝ) ≤ N).trans d.fit.low)
    (d.fit.pos hj.le) (hr.trans hu) (Real.exp_pos _) ht (d.annularVelocity hj X) hf
  have hh : ∀ᵐ z ∂(ν₀).restrict (E ∩ S), z ∈ E ∩ S := ae_restrict_mem (hE.inter hS)
  have hp := d.mild_motion_separation e hσ hj X (by decide : 128 ≠ 0) hu hk hg
    (μ:=(ν₀).restrict (E ∩ S)) Measure.restrict_le_self
    (by filter_upwards [hh,ae_mono Measure.restrict_le_self ha] with z hz hz'; exact hz' hz.1)
    c (fun l => (hm l).capped.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) u
  have hA := s.pos
  exact hp.mono (contact_thermal_power hA hk' hg hg'
    (nonneg_of_mul_nonneg_right (hm (c.label u.1)).pos (by positivity)) v _)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
