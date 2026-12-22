import PaperAlignment.PowerLensSwitchMajor
import PaperAlignment.PowerLensSwitchPhysical

/-! Monotonicity transfers all the row bounds from the restricted charge to the full height. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildFaceulMildResultiEarlierMildFaceFullUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory
variable [HeatRatio]
variable {a v o : ℕ} {H K₀ τ y : ℝ} {e : s.Shot y}

def MildFaceFullFront (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (k a v o : ℕ) (H K₀ τ : ℝ) (p : PT) :=
  let V := d.shortRowEntry hσ hi X e.bound e.arc p
  let Q := d.mildFullMajor hσ X H k
  Bound ν₀ 128 V (A^(a+1)*Q) ∧
  (∀ u : ℝ, 0 ≤ u →
    let S := A^a*(Real.exp (-(τ*u))*Q) + Real.exp (-(K₀+2)*A)*H
    (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
    ∀ U : ℝ, (if i = k then u else u+motionWindow M N θ)*Real.exp y ≤ U →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | sourceInfo W (s.grid.firstFace y) p.1 U] z) S) ∧
  ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
    ((∀ i ∈ I, d.JumpTrigger e (S i)) ∨ (∀ i ∈ I, d.JumpTriggerRatio e (S i)) ∨
      (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+1+v+o))⁻¹)^128)) →
    Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*Q)

def MildFaceFullPost (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (hj : j < s.grid.k) (k a : ℕ) (H K₀ τ : ℝ) (p : PT) :=
  let V := d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p
  let Q := d.mildFullMajor hσ X H k
  Bound ν₀ 128 V (A^(a+1)*Q) ∧
  (∀ u : ℝ, 0 ≤ u →
    let S := A^a*(Real.exp (-(τ*(u/2)))*Q) + Real.exp (-(K₀+2)*A)*H
    (u*Real.exp (fz) ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
    ∀ U : ℝ, (if i = k then u else u+2*motionWindow M N θ)*Real.exp (fz) ≤ U →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | sourceInfo W (j+1) p.1 U] z) (S+S)) ∧
  ∀ v o : ℕ, ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
    (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+1+v+o))⁻¹)^128) →
    Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*Q)


theorem mild_face_full_front (hk : k < endIndex) (hreg : Regime C N θ)
    (hy : rad k ≤ Real.exp y) (hi₁ : k ≤ i) (hi₂ : i ≤ k+1) (hi : i ≤ endIndex) (p : PT)
    (hm : d.paperMajor X H k ≤ d.mildFullMajor hσ X H k)
    (h : d.MildPaper hσ e X k a H K₀ τ ∧ d.MildRare hσ e X k (a+1) H ∧
      d.MildSuppression hσ e X k v o H ∧ d.MildSuppressionRatio hσ e X k v o H) :
    d.MildFaceFullFront hσ hi X e k a v o H K₀ τ p := by
  obtain ⟨hl,hr,ht,hu⟩ := h
  obtain ⟨hb,hE⟩ := hr hi₁ hi₂ hi p
  have ha := s.pos
  refine ⟨hb.mono (mul_le_mul_of_nonneg_left hm (by positivity)),?_,?_⟩
  · intro u h₀' S
    obtain ⟨h₁,h₂⟩ := d.projection_mild_rows (e:=e) hσ hk hreg hy hl hi₁ hi₂ hi p u h₀'
    have h₃ : A^a*(Real.exp (-(τ*u))*d.paperMajor X H k)+Real.exp (-(K₀+2)*A)*H ≤ S :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
        (pow_nonneg ha.le a)) le_rfl
    exact ⟨fun hd => (h₁ hd).mono h₃,fun U hU => (h₂ U hU).mono h₃⟩
  intro ι I S hI he
  have h₃ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (A^v)⁻¹)
  rcases he with h₁ | h₂ | h₄
  · exact (ht hi₁ hi₂ hi p I S hI h₁).mono h₃
  · exact (hu hi₁ hi₂ hi p I S hI h₂).mono h₃
  exact (hE v o I S hI h₄).mono h₃

theorem mild_face_full_post (hk : k < endIndex) (hreg : Regime C N θ)
    (hy : rad k ≤ Real.exp (fz)) (hi₂ : i ≤ k+1) (hi : i ≤ endIndex) (hj : j < s.grid.k) (p : PT)
    (hm : d.paperMajor X H k ≤ d.mildFullMajor hσ X H k)
    (h : d.MildFacePost hσ hi X hj k a H K₀ τ p) :
    d.MildFaceFullPost hσ hi X hj k a H K₀ τ p := by
  obtain ⟨hb,hl,hr⟩ := h
  have ha := s.pos
  refine ⟨hb.mono (mul_le_mul_of_nonneg_left hm (by positivity)),?_,?_⟩
  · intro u h₀' S
    obtain ⟨h₁,h₂⟩ := hl u h₀'
    have h₃ : A^a*(Real.exp (-(τ*(u/2)))*d.paperMajor X H k)+Real.exp (-(K₀+2)*A)*H ≤ S :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
        (pow_nonneg ha.le a)) le_rfl
    refine ⟨fun hd => (h₁ hd).mono h₃,?_⟩
    intro U hU
    let V := d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p
    have hc : (ν₀)[V | sourceInfo W (j+1) p.1 U] =ᵐ[ν₀]
        (ν₀)[V | (rawInfo W (testing U p.1)).space] := by
      refine sourceInfo_projection (hb.integral (by decide)) (d.prefix_short_all hσ hi X hj
        (s.grid.arc_left (j+1)) ?_ p)
      intro l hl
      refine (d.level_le hk.le (Nat.le_of_lt_succ (hl.trans_le hi₂)) hreg).trans (s.grid.first_le ?_)
      exact ((Real.log_le_iff_le_exp (d.fit.pos hk.le)).mpr hy).trans (s.grid.arc_left (j+1)).2
    exact (projection_bound hc (h₂ U hU)).mono (add_le_add h₃ h₃)
  intro v o ι I S hI he
  exact (hr v o I S hI he).mono (mul_le_mul_of_nonneg_left hm (by positivity))


end Board
end Gauge
end Critical.Shield.Method.Vary
end

