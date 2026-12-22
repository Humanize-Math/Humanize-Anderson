import PaperAlignment.EarlierFaceMajor
import PaperAlignment.PowerLensMildSupport
import PaperAlignment.PowerLensUniformPeak

/-! The actual whole-law height of the finite family of boundary rows, with all entries taken before the motion at that radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildFaceulMildResultiEarlierFaceMajorUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open scoped ENNReal

/-- This supremum is taken over both endpoints and the original law, without the safety restriction. -/
def mildFullPeak (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV) : ℝ≥0∞ :=
  let e := s.scheduled d.fit d.small hi
  ⨆ p, eLpNorm (d.shortRowEntry hσ hi X e.bound e.arc p) 128 ν₀

def mildFullHeight (d : Board s w N θ M) (X : TangentV) (H : ℝ) :=
  H + (Finset.range (endIndex+1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun i => (rad i / (r₀))^(1/4:ℝ) * (d.mildFullPeak hσ (min_le_right i (endIndex)) X).toReal)

def mildFullMajor (d : Board s w N θ M) (X : TangentV) (H : ℝ) (i : ℕ) :=
  ((r₀) / rad i)^(1/4:ℝ) * d.mildFullHeight hσ X H

theorem mild_face_full_charge (uσ : σ ≤ 1/100) (hi : i ≤ endIndex) (hf : d.mildFullPeak hσ hi X ≠ ⊤) :
    d.charge hi X ≤ (d.mildFullPeak hσ hi X).toReal := by
  unfold charge
  apply ENNReal.toReal_mono hf
  unfold Shot.blockNorm
  refine iSup_le fun p => ?_
  let e := s.scheduled d.fit d.small hi
  have he : d.rowEntry hi X e.bound e.arc p = e.blockEntry (h₀) (r₀) X (d.U hi X (ind i)) p :=
    funext (d.rowEntry_block hi X e p)
  rw [←he]
  have hy (q : PT) : Bound ν₀ 128 (d.shortRowEntry hσ hi X e.bound e.arc q)
      (d.mildFullPeak hσ hi X).toReal := by
    refine ⟨ENNReal.toReal_nonneg,d.shortRow_measured hσ hi X e.bound e.arc q,?_⟩
    rw [ENNReal.ofReal_toReal hf,Nat.cast_ofNat]
    exact le_iSup (fun p => eLpNorm (d.shortRowEntry hσ hi X e.bound e.arc p) 128 ν₀) q
  have hm := FreeSum.Probe.range_monotone ((h₀).contact e.bound e.arc).positive hσ
    (uσ.trans_lt (by norm_num : (1:ℝ)/100 < 1/16)) (d.running_measured_global hi X e.bound e.arc) p hy
  have hv := hm.upper
  rw [ENNReal.ofReal_toReal hf,Nat.cast_ofNat] at hv
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hv

theorem mild_face_full_major (uσ : σ ≤ 1/100) (H : ℝ) (hk : k ≤ endIndex)
    (hf : ∀ {i} (hi : i ≤ endIndex), d.mildFullPeak hσ hi X ≠ ⊤) :
    d.paperMajor X H k ≤ d.mildFullMajor hσ X H k := by
  have hr := d.fit.pos (Nat.zero_le _)
  have ht := d.fit.pos hk
  unfold paperMajor mildFullMajor
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold paperHeight mildFullHeight
  refine add_le_add le_rfl (Finset.sup'_le _ _ (fun i hi => ?_))
  have hm := d.fit.pos (min_le_right i (endIndex))
  have hi' : i ≤ endIndex := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hu := d.fit.pos hi'
  refine le_trans (mul_le_mul_of_nonneg_left
    (d.mild_face_full_charge hσ X uσ _ (hf (min_le_right i (endIndex)))) (by positivity)) ?_
  exact Finset.le_sup' (fun i => (rad i / (r₀))^(1/4:ℝ) *
    (d.mildFullPeak hσ (min_le_right i (endIndex)) X).toReal) hi

theorem mild_face_full_finite (hi : i ≤ endIndex) (hreg : Regime C N θ)
    {H : ℝ} {a : ℕ} (hp : ∀ {k}, k < endIndex → ∀ t : ℝ, rad k ≤ Real.exp t →
      Real.exp t ≤ rad (k+1) → ∀ e : s.Shot t, d.MildRare hσ e X k a H) :
    d.mildFullPeak hσ hi X ≠ ⊤ := by
  have hidx : 0 < endIndex := Nat.cast_pos.mp d.fit.blocks
  let k := i-1
  have hk : k < endIndex := by unfold k; omega
  have hk₁ : k ≤ i := Nat.sub_le i 1
  have hk₂ : i ≤ k+1 := by unfold k; omega
  have he : Real.exp (Real.log (rad i)) = rad i := Real.exp_log (d.fit.pos hi)
  let e := s.scheduled d.fit d.small hi
  have hh : d.MildRare hσ e X k a H := hp hk (Real.log (rad i)) ((d.fit.site_le hreg hk₁ hi).trans_eq he.symm)
    (he.trans_le (d.fit.site_le hreg hk₂ hk)) e
  apply ne_of_lt
  refine lt_of_le_of_lt (b:=ENNReal.ofReal (A^a*d.paperMajor X H k)) ?_ ENNReal.ofReal_lt_top
  unfold mildFullPeak
  refine iSup_le fun p => ?_
  simpa only [Nat.cast_ofNat] using (hh hk₁ hk₂ hi p).1.upper


end Board
end Gauge
end Critical.Shield.Method.Vary
end

