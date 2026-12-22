import Critical.TangentSweepPrior
import Critical.SpatialTotalStable
import Critical.OriginFieldRamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepReachFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)

open Shot Alarm.OffBall Spatial.Gate
variable [StandardBorelSpace Ω] [Nonempty Ω]


variable {k n : ℕ} {γ T Y : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_reach (a : s.Account Y) (hk : k ≤ s.grid.k) (hT : 0 ≤ T)
    (hf : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u, ∃ E : Set (ℕ → Ω),
      (ν₀).real E ≤ T ∧ ∀ z ∉ E, d.SweepThin z k n γ) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ T ∧
      ∀ z ∉ E, h.SweepThin z k n γ := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose v E he hh using hg
  let G := {z | ¬ h.SweepThin z k n γ}
  have hx : (ν₀).real G ≤ T := by
    refine bounded_limit hT ?_ he
    filter_upwards [h.sample_move (Y:=Y) v hb] with z hz h'
    by_contra hn
    obtain ⟨p,hp',hu⟩ := exists_seq_forall_of_frequently (show ∃ᶠ i in atTop, z ∉ E i
      from not_eventually.mp hn)
    exact h' (sparse_limit (G:=fun i j => (v (p i)).frozenMask j z)
      (fun l hl => h.frozen_mask_limit (fun i => v (p i)) a (hl.trans_le hk) (hz.comp hp'))
      (fun i _ => (s.grid.pos (i+1)).le) (sq_nonneg _)
      (fun i => le_rfl) (fun i => hh (p i) z (hu i)))
  refine ⟨toMeasurable (ν₀) G,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact hx
  intro z hz
  exact Classical.byContradiction fun hn => hz (subset_toMeasurable (ν₀) G hn)

theorem sweep_plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ 2*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ : ℝ), 0 < γ ∧ ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
      {k : ℕ} (_hk : k ≤ s.grid.k), w ∈ Plate β J A →
      s.grid.logPoint k ≤ -β*A-1 →
      Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, hw.self_of_nhds.SweepThin z k n γ := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (sweep_interior W φ m hb hf hc hT hh hδ hu),eventually_gt_atTop 0]
    with R hr hr'
  filter_upwards [ht.eventually hr,eventually_gt_atTop 0] with J hJ hJ'
  obtain ⟨M,hd⟩ := eventually_atTop.mp hg
  obtain ⟨n,γ,hγ,he⟩ := hJ
  refine ⟨n,γ,hγ,?_⟩
  filter_upwards [he,Gauge.account W φ m B,eventually_gt_atTop (64*(2*J)),eventually_ge_atTop M]
    with A ha hm hl hn s w hw k hk hP hy hf'
  refine hw.self_of_nhds.sweep_reach (hm s) hk (by positivity) ?_
  refine (dense_modes hw hJ' hl hr' hP hf').mono ?_
  rintro u ⟨d,h₁,h₂,h₃,h₄⟩
  obtain ⟨v⟩ := hd _ (hn.trans h₁)
  have ht' : s.grid.logPoint k < -β*(-u.1) := by
    have hh : -u.1 ≤ A+1 := by
      have h := Nat.lt_floor_add_one (-u.1)
      rw [h₂] at h
      exact h.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hh q.beta.le,hy,hu]
  exact ⟨d,ha d v hk h₁ h₂ ht' h₃ h₄⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
