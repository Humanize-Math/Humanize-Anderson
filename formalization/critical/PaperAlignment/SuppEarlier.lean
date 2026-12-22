import PaperAlignment.SuppPast
import PaperAlignment.SuppJoint

/-! A gap of thirty powers gives arbitrary inverse powers on activation
events for an actual earlier boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suppEarlierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall

private theorem earlier_radius {n r : ℝ} (ha : 16 ≤ A) (hn : A ≤ n)
    (hr : n^30*Real.exp t ≤ r) :
    16*A^2*Real.exp t ≤ r*n^(-20:ℝ) := by
  have ha' : 0 ≤ A := by linarith only [ha]
  have hn' : 0 < n := by linarith only [ha,hn]
  have hp : 16*A^2 ≤ n^10 := by
    refine le_trans (mul_le_mul ((ha.trans hn).trans
      (le_self_pow₀ (by linarith only [ha,hn]) (by decide : (8:ℕ) ≠ 0)))
      (pow_le_pow_left₀ ha' hn 2) (sq_nonneg _) (by positivity)) ?_
    rw [←pow_add]
  rw [Real.rpow_neg hn'.le,show (20:ℝ) = ((20:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
    (by positivity : 0 ≤ n^20)).trans ?_)
  rw [mul_right_comm,←pow_add]
  exact hr

def EarlierSuppression (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ C₀ J₀ : ℝ, ∃ κ > 0,
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ M₀ : ℝ, ∀ v o : ℕ, ∀ᶠ N in atTop,
    ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) R →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {t : ℝ} (a : s.Shot t),
        -A ≤ t → t ≤ -A/100 → (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
      ∀ x : PT,
        let Z := d.rowEntry hk X a.bound a.arc x
        let S := d.room.self_of_nhds.safe (s.grid.firstFace t)
        ∀ a' : Course (Space Ω) m, A ≤ a'.i.length → AdmissibleRecord W φ q m 2 B J₀ a' →
        ∀ j < a'.r.k, withinCap a' P (C₀*a'.i.variance) (j+1) →
        m.padding φ a'.i a'.r 0 ≤ κ*Real.sqrt (a'.r.t (j+1)) →
        a'.i.length^30*Real.exp t ≤ Real.sqrt (a'.r.t (j+1)) →
        ∀ {ι : Type} (I : Finset ι) (E : ι → Set (Space Ω)), (I.card:ℝ) ≤ A^o →
        (∀ i ∈ I, ∃ u, CellBad W φ a' j u (E i)) →
        Bound ν₀ 128 ((⋃ i ∈ I, restore W ⁻¹' E i).indicator (S.indicator Z))
          ((A^v)⁻¹*pastSize ((ν₀).restrict S) 128 A H Z)
theorem earlier_suppression (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) (hcover : RestartCover W φ m B K)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hjoint : JointPrice W φ m B (pastCharge m K)) :
    EarlierSuppression W φ m B := by
  intro C₀ J₀
  obtain ⟨κ,hκ,h⟩ := hjoint C₀ J₀
  refine ⟨κ,hκ,?_⟩
  filter_upwards [earlier_piece W φ m hB family hl hcover hh hδ hβ hg] with R hR
  filter_upwards [hR] with J hJ
  intro M₀ v o
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h v o)
  filter_upwards [hJ M₀ v o,eventually_ge_atTop T,eventually_ge_atTop (16:ℝ)] with N hp hn ha
  intro A θ M C s w d hM g hw hv hy X H hf hs k hk t a ht ha' hi x Z S a' hlength hrecord
    j hj hcap hpad hgap ι I E hI hE
  have hz : AEStronglyMeasurable (S.indicator Z) ν₀ := (aestronglyMeasurable_indicator_iff
    (d.room.self_of_nhds.safe_meas a.bound)).mpr (d.rowEntry_measured hk X a.bound a.arc x)
  exact hT A (hn.trans d.fit.low) a' hlength hrecord j hj hcap hpad
    (le_trans ENNReal.toReal_nonneg (le_max_right _ _)) hz
    (earlier_radius (ha.trans d.fit.low) hlength hgap)
    (hp d hM g hw hv hy X hf hs hk a ht ha' hi x) I E hI hE

#print axioms earlier_suppression
end Board
end Gauge
end Critical.Shield.Method.Vary
