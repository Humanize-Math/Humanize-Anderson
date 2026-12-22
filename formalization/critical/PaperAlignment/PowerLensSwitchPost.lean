import PaperAlignment.EarlierBriefSwitch
import PaperAlignment.PowerLensMildReduce

/-! Post-switch bound with the full polynomial coefficient, separation, locality and suppression on arbitrary small events. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildFaceulMildResultiEarlierFacePostUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Alarm.OffBall Alarm.Selection
open scoped ProbabilityTheory
variable {a : ℕ} {H K₀ τ : ℝ}

def MildFacePost (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (hj : j < s.grid.k) (k a : ℕ) (H K₀ τ : ℝ) (p : PT) :=
  let V := d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p
  let Q := d.paperMajor X H k
  Bound ν₀ 128 V (A^(a+1)*Q) ∧
  (∀ u : ℝ, 0 ≤ u →
    let S := A^a*(Real.exp (-(τ*(u/2)))*Q) + Real.exp (-(K₀+2)*A)*H
    (u*Real.exp (fz) ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
    ∀ U : ℝ, (if i = k then u else u+2*motionWindow M N θ)*Real.exp (fz) ≤ U →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) (S+S)) ∧
  ∀ v o : ℕ, ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
    (∀ i ∈ I, MeasurableSet (S i) ∧ (ν₀).real (S i) ≤ ((A^(a+1+v+o))⁻¹)^128) →
    Bound ν₀ 64 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*Q)

theorem mild_face_post_paper (hk : k < endIndex) (hi₁ : k ≤ i) (hi₂ : i ≤ k+1)
    (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (hl : rad k ≤ Real.exp (fz)) (hu : Real.exp (fz) < rad (k+1))
    (hH : 0 ≤ H)
    (hp : ∀ t : ℝ, rad k ≤ Real.exp t → Real.exp t ≤ rad (k+1) → ∀ e : s.Shot t,
      d.MildPaper hσ e X k a H K₀ τ ∧ d.MildRare hσ e X k (a+1) H) (p : PT) :
    d.MildFacePost hσ hi X hj k a H K₀ τ p := by
  let b := min (Real.log (rad (k+1))) ((fz)+Real.log 2)
  have he := (Real.lt_log_iff_exp_lt (d.fit.pos hk)).mpr hu
  have hb : (fz) < b := lt_min he (lt_add_of_pos_right _ (Real.log_pos (by norm_num)))
  have ht : (fz) < s.grid.logPoint s.grid.k := (he.trans_le
    (s.scheduled d.fit d.small hk).arc.2).trans_le (s.grid.logPoint_mono (d.restart_level_open hk))
  have hm (t : ℝ) (ht' : t ∈ Ico (fz) b) :=
    hp t (hl.trans (Real.exp_le_exp.mpr ht'.1)) ((Real.le_log_iff_exp_le (d.fit.pos hk)).mp
      (ht'.2.le.trans (min_le_left _ _)))
  have hw (t : ℝ) (ht' : t ∈ Ico (fz) b) : Real.exp t ≤ Real.exp (fz)*2 := by
    have h : Real.exp t ≤ Real.exp ((fz)+Real.log 2) := Real.exp_le_exp.mpr (ht'.2.le.trans (min_le_right _ _))
    rwa [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
  have hf {F : ℝ} (h : ∀ t ∈ Ico (fz) b, ∀ e : s.Shot t,
      Bound ν₀ 128 (d.shortRowEntry hσ hi X e.bound e.arc p) F) :
      Bound ν₀ 128 (d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) p) F := by
    have hh := (d.brief_both hσ X (n:=128) (F:=F) (p:=p) hi hj ht hb MeasurableSet.univ
      (fun t ht' e => by rw [Set.indicator_univ];exact h t ht' e)).2
    rwa [Set.indicator_univ] at hh
  have hh (t : ℝ) (ht' : t ∈ Ico (fz) b) (e : s.Shot t) :=
    ((hm t ht' e).2 hi₁ hi₂ hi p).1
  have h₁ := hf hh
  refine ⟨h₁,?_,?_⟩
  · intro u hu' S
    constructor
    · intro hd
      refine hf ?_
      intro t ht' e
      refine ((hm t ht' e).1 hi₁ hi₂ hi p (u/2) (by positivity)).1 ?_
      exact (mul_le_mul_of_nonneg_left (hw t ht') (by positivity : 0 ≤ u/2)).trans
        ((by ring : u/2*(Real.exp (fz)*2) = u*Real.exp (fz)).le.trans hd)
    intro U hU
    refine d.brief_cond_post hσ X (p:=p) (F:=A^(a+1)*d.paperMajor X H k) hi hj ht hb
      U ?_
    intro t ht' e
    refine ⟨hh t ht' e,((hm t ht' e).1 hi₁ hi₂ hi p (u/2) (by positivity)).2 U ?_⟩
    have hn := d.fit.positive
    have hc : 0 ≤ motionWindow M N θ := by unfold motionWindow; positivity
    refine le_trans ?_ hU
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (hw t ht') (by positivity : 0 ≤ u/2)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (hw t ht') (by positivity : 0 ≤ u/2+motionWindow M N θ)).trans_eq
      (by ring)
  intro v o ι I S hI he
  exact jump_rare_input s.pos ((d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH))
    h₁ I S hI he


end Board
end Gauge
end Critical.Shield.Method.Vary
end

