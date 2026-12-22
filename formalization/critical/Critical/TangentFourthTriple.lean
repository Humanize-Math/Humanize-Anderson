import Critical.TangentFourthRough
import Critical.TangentFourthMark

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockTripleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference.Fourth (iter iter_add)
variable {ρ : ℝ} {T : Ω → Op}

theorem major_sum {J : Type} (s : Finset J) {f : J → Ω → ℝ}
    (h : ∀ i, Major P E 1 (f i) A) :
    Major P E 1 (fun z => ∑ i ∈ s, f i z) (s.card*A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact Major.fixed (by decide) le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm _ A]
    exact (h i).add ih

theorem Mark.plain (hw : 0 < w) (hu : w ≤ 1) (h : Mark P E w ρ A T)
    (hx : ∀ z, Flat w 0 B (X z)) (hy : ∀ z, Flat w 0 C (Y z)) (k : I) :
    Major P E 1 (fun z => |entry (T z*X z) (Y z) k|) (A*ρ*B*C) := by
  obtain ⟨b⟩ := Seed.cover hw
  let f (i) (z) := ‖⟪T z (slice b i (X z (e k))),Y z (e k)⟫_ℂ‖
  have hh (i) : Major P E 1 (f i) ((B*w^2*(C*w^2))*(A*ρ)) := by
    obtain ⟨U,hm,hc,hv⟩ := h.sparse (b.center i)
    have hg : Major P E 2 (U.indicator (fun _ => (1:ℝ))) ρ :=
      Major.flag (by decide) hm h.rate hc
    have hn := h.norm.product (n := 1) hg (Set.indicator_nonneg (fun _ _ => zero_le_one))
    have hb : 0 ≤ B := (hx (Classical.choice (Measure.nonempty_of_neZero (P : Measure Ω)))).pos
    have hh' : 0 ≤ C := (hy (Classical.choice (Measure.nonempty_of_neZero (P : Measure Ω)))).pos
    refine (hn.scale (by positivity : 0 ≤ B*w^2*(C*w^2))).mono le_rfl (.of_forall fun z => ?_)
    have hi := slice_inside b i (X z (e k))
    unfold f
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz,mul_one,← inner_conj_symm,Complex.norm_conj]
      have he := hy z
      refine (he.plain k ((h.localOp z _ _ _ hi).mono (by linarith only))).trans ?_
      exact (mul_le_mul_of_nonneg_left (((T z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hx z).slice_le hw b i k) (norm_nonneg _)))
        (by positivity)).trans_eq (by ring)
    · rw [Set.indicator_of_not_mem hz,hv z hz _ hi,inner_zero_left,norm_zero,mul_zero,mul_zero]
  have hb : 0 ≤ B := (hx (Classical.choice (Measure.nonempty_of_neZero (P : Measure Ω)))).pos
  have hc : 0 ≤ C := (hy (Classical.choice (Measure.nonempty_of_neZero (P : Measure Ω)))).pos
  have ha := h.norm.1
  have hr := h.rate
  refine (major_sum Finset.univ hh).mono ?_ (.of_forall fun z => ?_)
  · rw [Finset.card_univ,Fintype.card_fin]
    exact le_trans (le_of_eq (by ring)) (mul_le_of_le_one_left
      (by positivity : 0 ≤ A*ρ*B*C) (b.number hw hu))
  · unfold entry f
    conv_lhs => rw [ContinuousLinearMap.mul_apply,← slice_sum b (X z (e k)),map_sum,sum_inner]
    exact (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)

theorem Mark.pair (hw : 0 < w) (hu : w ≤ 1) (h : Mark P E w ρ A T)
    (hx : ∀ z, Flat w n B (X z)) (hy : ∀ z, Flat w n C (Y z))
    (ds : List I) (hd : ds.length = n) (k : I) :
    Major P E 1 (fun z => |iter ds (entry (T z*X z) (Y z)) k|)
      (price w (149^n*(A*ρ*B*C)) ds) := by
  induction ds generalizing n A B C T X Y with
  | nil =>
    subst n
    simp only [List.length_nil,pow_zero,one_mul,price_empty,iter]
    exact h.plain hw hu hx hy k
  | cons d ds ih =>
    subst n
    rw [List.length_cons] at hx hy ⊢
    have xl (z) := (hx z).of_le (Nat.le_succ _)
    have yl (z) := (hy z).of_le (Nat.le_succ _)
    have ha := ih (h.next hw hu d) xl (fun z => (yl z).right d) rfl
    have hb := ih h (fun z => (hx z).next hw.le d) (fun z => (yl z).right d) rfl
    have hc := ih (h.left d) xl (fun z => (hy z).next hw.le d) rfl
    have he (z) : (TwoLoop.Return.Difference.Fourth.diff d (entry (T z*X z) (Y z))) =
        fun k =>
          (entry (act d T z * X z) (Y z * shift d) k +
          entry (T z*act d X z) (Y z * shift d) k) +
          entry ((shift d*T z)*X z) (act d Y z) k := by
      rw [entry_diff]
      funext j
      simp only [act,bracket_mul,entry,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply,inner_add_left,Complex.add_re]
    simp only [iter,he,iter_add]
    refine ((ha.add hb).add hc).mono (le_of_eq ?_) (.of_forall fun z => ?_)
    · rw [price_cons,← price_add,← price_add,pow_succ]
      congr 1
      ring
    · exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)

theorem Mark.fourth (hw : 0 < w) (hu : w ≤ 1) (h : Mark P E w ρ A T)
    (hx : ∀ z, Flat w 4 B (X z)) (hy : ∀ z, Flat w 4 C (Y z)) :
    Fourth P E w (149^4*(A*ρ*B*C)) (fun z => entry (T z*X z) (Y z)) := by
  have hb : 0 ≤ B := (hx (Classical.choice (Measure.nonempty_of_neZero (P : Measure Ω)))).pos
  have hc : 0 ≤ C := (hy (Classical.choice (Measure.nonempty_of_neZero (P : Measure Ω)))).pos
  have ha := h.norm.1
  have hr := h.rate
  exact ⟨by positivity,fun ds hd k => h.pair hw hu hx hy ds hd k⟩


theorem Fourth.extend {U : Ω → I → ℝ} (h : Fourth P E w A U) (he : MeasurableSet E) :
    Fourth P Set.univ w A (E.indicator U) := by
  refine ⟨h.pos,?_⟩
  intro ds hd k
  obtain ⟨ha,F,hF,hc,hp,hx⟩ := h.bound ds hd k
  refine ⟨ha,F,hF,hc,hp,?_⟩
  rw [Measure.restrict_univ]
  filter_upwards [(ae_restrict_iff' he).mp hx] with z hz
  by_cases hu : z ∈ E
  · rw [Set.indicator_of_mem hu]; exact hz hu
  · rw [Set.indicator_of_not_mem hu]
    refine le_trans (rough_iter ds (le_rfl : (0:ℝ) ≤ 0) (fun l => ?_) k) ?_
    · simp
    · simpa only [mul_zero,zero_mul] using hp z


end Critical.Trajectory.FirstContact.Outer.Block

