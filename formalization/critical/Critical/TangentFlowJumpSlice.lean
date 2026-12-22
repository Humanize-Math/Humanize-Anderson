import Critical.TangentFourthTriple

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockFlowJumpSliceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- A local dual bound, with an eighth moment allowed for each wave.
The center is chosen before the random sample. -/
def PatchBound (P : ProbabilityMeasure Ω) (E : Set Ω) (w B : ℝ) (F : Ω → H) : Prop :=
  0 ≤ B ∧ ∀ x : UnitTorus, ∃ d : Ω → ℝ, (∀ z, 0 ≤ d z) ∧ Major P E 8 d B ∧
    ∀ z, ∀ v, Inside v x (2*w) → ‖⟪F z,v⟫_ℂ‖ ≤ d z*w^2*‖v‖

theorem PatchBound.flat (hx : ∀ z, Flat w n B (X z)) (k : I) :
    PatchBound P E w B (fun z => X z (e k)) := by
  have hb : 0 ≤ B := (hx (Classical.choice (Measure.nonempty_of_neZero (P : Measure Ω)))).pos
  exact ⟨hb,fun _ => ⟨fun _ => B,fun _ => hb,Major.fixed (by decide) hb,
    fun z _ hv => (hx z).plain k hv⟩⟩

theorem PatchBound.local_slice (hw : 0 < w) (h : PatchBound P E w B F)
    (b : Seed.Cover w) (i : Fin b.n) :
    Major P E 8 (fun z => ‖slice b i (F z)‖) (w^2*B) := by
  obtain ⟨d,hd,hb,hh⟩ := h.2 (b.center i)
  refine (hb.scale (sq_nonneg w)).mono le_rfl (.of_forall fun z => ?_)
  let u := slice b i (F z)
  have he : ‖⟪u,F z⟫_ℂ‖ = ‖u‖^2 := by
    rw [← slice_inner b i (F z) (F z),inner_self_eq_norm_sq_to_K,norm_pow]
    simp [u]
  have hc : Inside u (b.center i) (2*w) :=
    (slice_inside b i (F z)).mono (by linarith only [hw])
  have hg := hh z u hc
  rw [← inner_conj_symm,Complex.norm_conj,he,sq,mul_comm (d z)] at hg
  rcases (norm_nonneg u).eq_or_lt with hz|hz
  · exact hz.symm.le.trans (mul_nonneg (sq_nonneg _) (hd _))
  · exact le_of_mul_le_mul_right hg hz

theorem Mark.vector (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ ρ)
    (h : Mark P E w (ρ^2) A T) (hx : PatchBound P E w B F) (hy : PatchBound P E w C G) :
    Major P E 1 (fun z => ‖⟪G z,T z (F z)⟫_ℂ‖) (A*ρ*B*C) := by
  obtain ⟨b⟩ := Seed.cover hw
  let f (i) (z) := ‖⟪G z,T z (slice b i (F z))⟫_ℂ‖
  have hh (i) : Major P E 1 (f i) (w^2*(A*(ρ*(C*(w^2*B))))) := by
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
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz,one_mul]
      refine (hg z _ ((h.localOp z _ _ _ hi).mono (by linarith only))).trans ?_
      exact (mul_le_mul_of_nonneg_left ((T z).le_opNorm _)
        (mul_nonneg (hd z) (sq_nonneg _))).trans_eq (by ring)
    · rw [Set.indicator_of_not_mem hz,hv z hz _ hi,inner_zero_right,norm_zero,zero_mul,
        mul_zero,mul_zero]
  have ha := h.norm.1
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

