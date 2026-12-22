import Critical.AlarmMassSlices
import Critical.TangentFourthAction

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockFlatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure Flat (w : ℝ) (n : ℕ) (A : ℝ) (M : Op) : Prop where
  pos : 0 ≤ A
  bound : ∀ ds : List I, ds.length ≤ n → ∀ k : I, ∀ {x : UnitTorus} {v : H},
    Inside v x (2*w) →
      ‖⟪bracketList ds M (e k),v⟫_ℂ‖ ≤ price w A ds * w^2 * ‖v‖

theorem Flat.increase (h : Flat w n A M) (hw : 0 ≤ w) (hc : A ≤ B) :
    Flat w n B M := by
  refine ⟨h.pos.trans hc,?_⟩
  intro ds hd k x v hv
  exact (h.bound ds hd k hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (pow_nonneg hw _)) (tariff_nonneg _))
      (sq_nonneg _)) (norm_nonneg _))

theorem Flat.next (h : Flat w (n+1) A M) (hw : 0 ≤ w) (d : I) :
    Flat w n (A*(w*cost d)) (Modulation.bracket (shift d) M) := by
  refine ⟨mul_nonneg h.pos (mul_nonneg hw (cost_nonneg _)),?_⟩
  intro ds hd k x v hv
  rw [← price_cons]
  exact h.bound (d::ds) (Nat.succ_le_succ hd) k hv

theorem Flat.of_le (h : Flat w n A M) {l : ℕ} (hl : l ≤ n) :
    Flat w l A M := ⟨h.pos,fun ds hd => h.bound ds (hd.trans hl)⟩

theorem Flat.plain (h : Flat w n A M) (k : I) (hv : Inside v x (2*w)) :
    ‖⟪M (e k),v⟫_ℂ‖ ≤ A*w^2*‖v‖ := by
  simpa only [price_empty,bracketList] using h.bound [] (Nat.zero_le n) k hv

theorem Flat.slice_le (h : Flat w n A M) (hw : 0 < w)
    (b : Seed.Cover w) (i : Fin b.n) (k : I) : ‖slice b i (M (e k))‖ ≤ A*w^2 := by
  let f := M (e k)
  let u := slice b i f
  have he : ‖⟪u,f⟫_ℂ‖ = ‖u‖^2 := by
    rw [← slice_inner b i f f,inner_self_eq_norm_sq_to_K,norm_pow]
    simp [u]
  have hc : Inside u (b.center i) (2*w) :=
    (slice_inside b i f).mono (by linarith only [hw])
  have hg := h.plain k hc
  change ‖⟪f,u⟫_ℂ‖ ≤ _ at hg
  rw [← inner_conj_symm,Complex.norm_conj,he,sq] at hg
  rcases (norm_nonneg u).eq_or_lt with hz|hz
  · exact hz.symm.le.trans (mul_nonneg h.pos (sq_nonneg _))
  · exact le_of_mul_le_mul_right hg hz

theorem slice_mode (hw : 0 < w) (b : Seed.Cover w) (i : Fin b.n) (k : I) :
    ‖slice b i (e k)‖ ≤ 16*w^2 := by
  rw [← mul_one (16*w^2)]
  apply slice_lp b i hw zero_le_one
  filter_upwards [torusOperatorMode_coe (L := 1) k] with x hx
  rw [hx]
  simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]

theorem Tail.mode (h : Tail (2*w) κ A M) (hw : 0 < w) (hu : 2*w ≤ 1) (hk : 0 < κ)
    (k : I) (hv : Inside v x (2*w)) :
    ‖⟪M (e k),v⟫_ℂ‖ ≤ (64*packing κ)*A*w^2*‖v‖ := by
  have ht := mul_pos zero_lt_two hw
  obtain ⟨b⟩ := Seed.cover ht
  have ha := h.positive
  have he : ⟪M (e k),v⟫_ℂ = ∑ i, ⟪M (slice b i (e k)),v⟫_ℂ := by
    rw [← sum_inner,← map_sum,slice_sum]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (show
    (∑ i, Real.exp (-κ*(dist x (b.center i)/(2*w)))) * (64*A*w^2*‖v‖) ≤ _
      from (mul_le_mul_of_nonneg_right (decay_sum b ht hu hk _) (by positivity)).trans_eq
        (by ring)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := h.bound (slice_inside b i (e k)) hv
  rw [dist_comm] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (slice_mode ht b i k) (by positivity)) (norm_nonneg _)).trans_eq
      (by ring))

theorem flat_bound (hk : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w A : ℝ} {M : Op}, 0 < w → 2*w ≤ 1 →
      Tail (2*w) κ A M → Flat w n (C*A) M := by
  induction n generalizing κ with
  | zero =>
    refine ⟨64*packing κ,mul_nonneg (by norm_num) (pack_nn _),?_⟩
    intro w A M hw hu h
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) (pack_nn _)) h.positive,?_⟩
    intro ds hd k x v hv
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hd),price_empty]
    exact h.mode hw hu hk k hv
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih (half_pos hk)
    let C := max (64*packing κ) (2*B*(2+2/κ))
    have hc : 0 ≤ C :=
      le_trans (mul_nonneg (by norm_num) (pack_nn _)) (le_max_left _ _)
    refine ⟨C,hc,?_⟩
    intro w A M hw hu h
    have ha := h.positive
    refine ⟨mul_nonneg hc ha,?_⟩
    intro ds hn k x v hv
    cases ds with
    | nil =>
      rw [price_empty]
      exact (h.mode hw hu hk k hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left _ _) ha) (sq_nonneg _)) (norm_nonneg _))
    | cons d ds =>
      rw [price_cons,bracketList]
      have hd := cost_nonneg d
      have hh := hb hw hu (h.next (by positivity) hk d)
      refine (hh.increase hw.le ?_).bound ds (Nat.le_of_succ_le_succ hn) k hv
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right (64*packing κ) (2*B*(2+2/κ))) ha) (mul_nonneg hw.le hd))


end Critical.Trajectory.FirstContact.Outer.Block

