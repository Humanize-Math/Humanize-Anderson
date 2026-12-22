import PaperAlignment.EarlierFaceInterpolate
import PaperAlignment.EarlierFaceClaim

/-! Interpolation carries the suppression on the full law to every integer exponent less than 128. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceFineUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory
variable [HeatRatio]
variable {a v o : ℕ} {H K₀ τ y : ℝ} {e : s.Shot y}

def FaceFineFront (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (k a v o : ℕ) (H K₀ τ : ℝ) (p : PT) :=
  let V := d.rowEntry hi X e.bound e.arc p
  let Q := d.faceFullMajor X H k
  Bound ν₀ 128 V (A^(a+1)*Q) ∧
  (∀ u : ℝ, 0 ≤ u →
    let S := A^a*(Real.exp (-(τ*u))*Q) + Real.exp (-(K₀+2)*A)*H
    (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
    ∀ U : ℝ, (if i = k then u else u+motionWindow M N θ)*Real.exp y ≤ U →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) S) ∧
  ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
    ((∀ i ∈ I, d.JumpTrigger e (S i)) ∨ (∀ i ∈ I, d.JumpTriggerRatio e (S i)) ∨
      (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+1+faceUpgrade (a+2) v+o))⁻¹)^128)) →
    Bound ν₀ 127 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*Q)

def FaceFinePost (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (hj : j < s.grid.k) (k a : ℕ) (H K₀ τ : ℝ) (p : PT) :=
  let V := d.rowEntry hi X hj (s.grid.arc_left (j+1)) p
  let Q := d.faceFullMajor X H k
  Bound ν₀ 128 V (A^(a+1)*Q) ∧
  (∀ u : ℝ, 0 ≤ u →
    let S := A^a*(Real.exp (-(τ*(u/2)))*Q) + Real.exp (-(K₀+2)*A)*H
    (u*Real.exp (fz) ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
    ∀ U : ℝ, (if i = k then u else u+2*motionWindow M N θ)*Real.exp (fz) ≤ U →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) (S+S)) ∧
  ∀ v o : ℕ, ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
    (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+1+faceUpgrade (a+2) v+o))⁻¹)^128) →
    Bound ν₀ 127 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*Q)



theorem face_scale_cut {Q : ℝ} {S : Set (ℕ → Ω)} {V : (ℕ → Ω) → ℂ}
    (hA : 2 ≤ A) (hh : Bound ν₀ 128 V (A^(a+1)*Q))
    (hl : Bound ν₀ 64 (S.indicator V) ((A^faceUpgrade (a+2) v)⁻¹*Q)) :
    Bound ν₀ 127 (S.indicator V) ((A^v)⁻¹*Q) := by
  have ha : 0 < A := by linarith
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right hh.pos (by positivity)
  have hc : A^(a+1) ≤ A^(a+2) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  refine face_upgrade hA hQ (hh.major hl.measured ?_ |>.mono (mul_le_mul_of_nonneg_right hc hQ)) hl
  filter_upwards with z
  by_cases hz : z ∈ S <;> simp [hz]

theorem face_front_fine (hi : i ≤ endIndex) (p : PT)
    (h : d.FaceFullFront hi X e k a (faceUpgrade (a+2) v) o H K₀ τ p) :
    d.FaceFineFront hi X e k a v o H K₀ τ p := by
  obtain ⟨hb,hl,hr⟩ := h
  exact ⟨hb,hl,fun {_} I S hI he =>
    face_scale_cut (by linarith only [s.large] : 2 ≤ A) hb (hr I S hI he)⟩

theorem face_back_fine (hi : i ≤ endIndex) (hj : j < s.grid.k) (p : PT)
    (h : d.FaceFullPost hi X hj k a H K₀ τ p) :
    d.FaceFinePost hi X hj k a H K₀ τ p := by
  obtain ⟨hb,hl,hr⟩ := h
  exact ⟨hb,hl,fun v o {_} I S hI he =>
    face_scale_cut (by linarith only [s.large] : 2 ≤ A) hb (hr _ o I S hI he)⟩

theorem face_switch_fine (hk : k < endIndex) (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (hu : Real.exp (fz) < rad (k+1)) (p : PT)
    (hf : ∀ e : s.Shot (fz), d.FaceFineFront hi X e k a v o H K₀ τ p)
    (hp : d.FaceFinePost hi X hj k a H K₀ τ p)
    (hl : Bound ν₀ 64 (d.faceEntry hi X hj p) ((A^faceUpgrade (a+2) v)⁻¹*d.faceFullMajor X H k)) :
    Bound ν₀ 127 (d.faceEntry hi X hj p) ((A^v)⁻¹*d.faceFullMajor X H k) := by
  have he := (Real.lt_log_iff_exp_lt (d.fit.pos hk)).mpr hu
  have ht : (fz) < s.grid.logPoint s.grid.k := (he.trans_le
    (s.scheduled d.fit d.small hk).arc.2).trans_le (s.grid.logPoint_mono (d.restart_level_open hk))
  have hl' : j+1 < s.grid.k := lt_of_not_ge fun h => not_le.mpr ht (s.grid.logPoint_mono h)
  let Q := d.faceFullMajor X H k
  have hh (l : ℕ) (hl : l ≤ s.grid.k) (ht : (fz) ∈ s.grid.arc l)
      (he : s.grid.firstFace (fz) = l) :
      Bound ν₀ 128 (d.rowEntry hi X hl ht p) (A^(a+1)*Q) := by
    subst l
    exact (hf ⟨hl,ht⟩).1
  have hb := hh _ hj.le (s.grid.arc_right j) (face_first hj (s.grid.log_rise hl') le_rfl)
  have hA : 2 ≤ A := by linarith only [s.large]
  have ha := s.pos
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_right hb.pos (by positivity)
  refine face_upgrade hA hQ ((hp.1.sub hb (by decide)).mono ?_) hl
  change A^(a+1)*Q + A^(a+1)*Q ≤ A^(a+2)*Q
  rw [←add_mul,←two_mul,pow_succ A (a+1),mul_comm (A^(a+1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) hQ


end Board
end Gauge
end Critical.Shield.Method.Vary
end