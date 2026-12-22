import PaperAlignment.EarlierUniRectEvent

/-! Combine separated and near-response coefficients, including the case of arbitrary endpoint separation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectRemoteUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
open Alarm.OffBall Alarm.Selection
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {σ D γ η Z δ₀ P₀ B₀ δ χ D₅ K₂ H : ℝ} {a b₀ g : EarlierDrift}
variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {rule : BriefRule q hσ} {ρ c : ℕ}
variable {Λ Λ' Δ Δ' Δ'' : Set (ℕ → Ω)} {e} {d} {X : TangentV} {err : (ℕ → Ω) → ℝ}
variable {S : Set (ℕ → Ω)}

variable {K₁ K₂' : PT → ℂ} {W₀ : PT → ℝ} {z z' : ℕ → Ω} {U L₀ : ℝ} {p : PT}

theorem rect_compact_pair {hi : i ≤ endIndex} (hA : 10 ≤ A)
    (h₁ : d.UniCompact hi c K₁ K₁ W₀ 0) (h₂ : d.UniCompact hi c K₂' K₂' W₀ 0) :
    d.UniCompact hi (c+1) K₁ K₂' W₀ 2 := by
  classical
  have hn : 2 ≤ (n₀) := by linarith only [hA,Nat.lt_floor_add_one A]
  have hx : 2*(n₀)^c ≤ (n₀)^(c+1) := by
    rw [pow_succ,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have hc : (n₀)^c ≤ (n₀)^(c+1) := (le_mul_of_one_le_left (by positivity) one_le_two).trans hx
  obtain ⟨h₁,_,hw,hm,hk,I,J,hI,hJ,hij⟩ := h₁
  obtain ⟨h₂,_,_,_,hk',I',J',hI',hJ',hij'⟩ := h₂
  refine ⟨h₁,h₂,hw,hm.trans hc,?_,I ∪ I',J ∪ J',?_,?_,?_⟩
  · intro u
    refine ⟨(hk u).1,(hk' u).1,?_⟩
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hk u).1 (hk' u).1)
  · have hh : ((I ∪ I').card:ℝ) ≤ I.card + (I'.card:ℝ) := by exact_mod_cast Finset.card_union_le I I'
    linarith only [hI,hI',hh,hx]
  · have hh : ((J ∪ J').card:ℝ) ≤ J.card + (J'.card:ℝ) := by exact_mod_cast Finset.card_union_le J J'
    linarith only [hJ,hJ',hh,hx]
  intro u hu
  rcases hu with hu|hu
  · have ht := hij u (.inl hu)
    exact ⟨Finset.mem_union.mpr (.inl ht.1),Finset.mem_union.mpr (.inl ht.2)⟩
  have ht := hij' u (.inl hu)
  exact ⟨Finset.mem_union.mpr (.inr ht.1),Finset.mem_union.mpr (.inr ht.2)⟩

theorem rect_compact_relax {hi : i ≤ endIndex} (hA : 10 ≤ A) (hL : L₀ ≤ 2)
    (h : d.UniCompact hi c K₁ K₂' W₀ L₀) :
    d.UniCompact hi (c+1) K₁ K₂' W₀ 2 := by
  have hn : 1 ≤ (n₀) := by linarith only [hA,Nat.lt_floor_add_one A]
  have hc : (n₀)^c ≤ (n₀)^(c+1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hn
  obtain ⟨h₁,h₂,hw,hm,hk,I,J,hI,hJ,hij⟩ := h
  refine ⟨h₁,h₂,hw,hm.trans hc,?_,I,J,hI.trans hc,hJ.trans hc,hij⟩
  intro u
  obtain ⟨ha,hb,hc'⟩ := hk u
  exact ⟨ha,hb,hc'.trans (mul_le_mul_of_nonneg_right hL ((norm_nonneg _).trans ha))⟩

def rectDecay (rule : BriefRule q hσ) (uσ : σ ≤ 1/100) (χ : ℝ) :=
  min (χ/2) (min (rule.κ/6) (lensDecay q hσ uσ/10)/1920)

theorem rect_decay_pos (rule : BriefRule q hσ) (uσ : σ ≤ 1/100) (hχ : 0 < χ) :
    0 < rectDecay rule uσ χ := by
  have := rule.hκ
  have : 0 < lensDecay q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1
  unfold rectDecay
  positivity

theorem rect_remote_pair {hi : i ≤ endIndex}
    (hu : 1920*Real.exp y ≤ U) (hd : U/1920 ≤ dist p.1 p.2)
    (h₁ : d.UniRemote hi y uσ rule a f P₀ p K₁)
    (h₂ : d.UniRemote hi y uσ rule a f P₀ p K₂') (χ : ℝ) (u : PT)
    (h : dist u.1 u.2 < U/3840) :
    ‖K₁ u-K₂' u‖ ≤ 6*Real.exp (-(rectDecay rule uσ χ*(U/Real.exp y)))*
       d.uniMajorant hi y uσ rule a f P₀ p u := by
  let v := U/1920/Real.exp y
  have hr := Real.exp_pos y
  have hv : 1 ≤ v := (le_div_iff₀ hr).mpr (by linarith only [hu])
  have he : v*Real.exp y = U/1920 := div_mul_cancel₀ _ hr.ne'
  have hu' : dist u.1 u.2 < v*Real.exp y/2 := by rw [he]; linarith only [h]
  have hp := (h₁.2 v hv (he.le.trans hd) u).resolve_left (not_le.mpr hu')
  have hp' := (h₂.2 v hv (he.le.trans hd) u).resolve_left (not_le.mpr hu')
  have hw := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hp) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add hp hp').trans ?_)
  rw [← add_mul,← add_mul,show (3:ℝ)+3=6 by norm_num]
  have hU : 0 ≤ U := (by positivity : 0 ≤ 1920*Real.exp y).trans hu
  apply mul_le_mul_of_nonneg_right _ hw
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ U/Real.exp y)).trans_eq
    (by unfold v; ring)


end Board
end Gauge
end Critical.Shield.Method.Vary
end