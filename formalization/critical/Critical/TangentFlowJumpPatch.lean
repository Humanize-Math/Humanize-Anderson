import Critical.TangentFlowJumpSlice

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockFlowJumpPatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

variable {ρ : ℝ} {T : Ω → Op} {F G : Ω → H}

/-- Only the operator norm on inputs supported within one cell is
tested. Thus a mask velocity does not need a global spatial maximum. -/
def LocalMark (P : ProbabilityMeasure Ω) (E : Set Ω) (w ρ A : ℝ) (T : Ω → Op) : Prop :=
  0 ≤ A ∧ ∀ x : UnitTorus, ∃ U : Ω → Op, Mark P E w ρ A U ∧
    ∀ z f, Inside f x w → T z f = U z f

theorem LocalMark.vector (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ ρ)
    (p : LocalMark P E w (ρ^2) A T) (hx : PatchBound P E w B F) (hy : PatchBound P E w C G) :
    Major P E 1 (fun z => ‖⟪G z,T z (F z)⟫_ℂ‖) (A*ρ*B*C) := by
  obtain ⟨b⟩ := Seed.cover hw
  let f (i) (z) := ‖⟪G z,T z (slice b i (F z))⟫_ℂ‖
  have hh (i) : Major P E 1 (f i) (w^2*(A*(ρ*(C*(w^2*B))))) := by
    obtain ⟨L,h,hL⟩ := p.2 (b.center i)
    obtain ⟨U,hm,hc,hv⟩ := h.sparse (b.center i)
    obtain ⟨d,hd,hb,hg⟩ := hy.2 (b.center i)
    have he : Major P E 4 (U.indicator (fun _ => (1:ℝ))) ρ :=
      Major.flag (by decide) hm hr (hc.trans_eq (by ring))
    have hj := hb.product (n := 4) (hx.local_slice hw b i) (fun _ => norm_nonneg _)
    have hn := he.product (n := 2) hj (fun z => mul_nonneg (hd z) (norm_nonneg _))
    have ha := h.norm.product (n := 1) hn (fun z => mul_nonneg
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (mul_nonneg (hd z) (norm_nonneg _)))
    refine (ha.scale (sq_nonneg w)).mono le_rfl (.of_forall fun z => ?_)
    have hi := slice_inside b i (F z)
    unfold f
    rw [hL z _ hi]
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz,one_mul]
      refine (hg z _ ((h.localOp z _ _ _ hi).mono (by linarith only))).trans ?_
      exact (mul_le_mul_of_nonneg_left ((L z).le_opNorm _)
        (mul_nonneg (hd z) (sq_nonneg _))).trans_eq (by ring)
    · rw [Set.indicator_of_not_mem hz,hv z hz _ hi,inner_zero_right,norm_zero,zero_mul,
        mul_zero,mul_zero]
  have ha := p.1
  have hb := hx.1
  have hc := hy.1
  refine (major_sum Finset.univ hh).mono ?_ (.of_forall fun z => ?_)
  · rw [Finset.card_univ,Fintype.card_fin]
    exact le_trans (le_of_eq (by ring)) (mul_le_of_le_one_left
      (by positivity : 0 ≤ A*ρ*B*C) (b.number hw hu))
  · unfold f
    conv_lhs => rw [← slice_sum b (F z),map_sum,inner_sum]
    exact norm_sum_le _ _


end Critical.Trajectory.FirstContact.Outer.Block

