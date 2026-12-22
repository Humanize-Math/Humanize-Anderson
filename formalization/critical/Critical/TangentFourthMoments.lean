import Critical.TangentFourthGauge
import Critical.TangentFourthPairing

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.Difference.Fourth (iter iter_add iter_sub iter_scale diff Control Estimate)
variable {U V : Ω → I → ℝ} {a : ℝ}

structure Fourth (P : ProbabilityMeasure Ω) (E : Set Ω) (w A : ℝ)
    (U : Ω → I → ℝ) : Prop where
  pos : 0 ≤ A
  bound : ∀ ds : List I, ds.length = 4 → ∀ k : I,
    Major P E 1 (fun z => |iter ds (U z) k|) (price w A ds)

theorem Rows.fourth (hw : 0 ≤ w) (h : Rows P E 2 4 w A X)
    (g : Rows P E 2 4 w B Y) : Fourth P E w (16*A*B) (fun z => entry (X z) (Y z)) := by
  have ha := h.pos
  have hb := g.pos
  refine ⟨by positivity,?_⟩
  intro ds hd k
  convert h.pair (p := 1) (by decide) hw g ds hd k using 1
  norm_num

namespace Fourth

theorem increase (h : Fourth P E w A U) (hw : 0 ≤ w) (hh : A ≤ B) :
    Fourth P E w B U := by
  refine ⟨h.pos.trans hh,?_⟩
  intro ds hd k
  exact (h.bound ds hd k).less (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (pow_nonneg hw _)) (tariff_nonneg _))

theorem add (h : Fourth P E w A U) (g : Fourth P E w B V) :
    Fourth P E w (A+B) (fun z => U z + V z) := by
  refine ⟨add_nonneg h.pos g.pos,?_⟩
  intro ds hd k
  rw [price_add]
  refine ((h.bound ds hd k).add (g.bound ds hd k)).mono le_rfl (.of_forall fun z => ?_)
  change |iter ds (fun j => U z j + V z j) k| ≤ _
  rw [iter_add]
  exact abs_add_le _ _

theorem sub (h : Fourth P E w A U) (g : Fourth P E w B V) :
    Fourth P E w (A+B) (fun z => U z - V z) := by
  refine ⟨add_nonneg h.pos g.pos,?_⟩
  intro ds hd k
  rw [price_add]
  refine ((h.bound ds hd k).add (g.bound ds hd k)).mono le_rfl (.of_forall fun z => ?_)
  change |iter ds (fun j => U z j - V z j) k| ≤ _
  rw [iter_sub]
  exact abs_sub _ _

theorem scale (h : Fourth P E w A U) (a : ℝ) :
    Fourth P E w (|a| * A) (fun z => a • U z) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.pos,?_⟩
  intro ds hd k
  refine ((h.bound ds hd k).scale (abs_nonneg a)).mono (le_of_eq ?_) (.of_forall fun z => ?_)
  · unfold price;ring
  · change |iter ds (fun j => a * U z j) k| ≤ _
    rw [iter_scale]
    exact (abs_mul _ _).le

theorem transfer (h : Fourth P E w A U)
    (hv : ∀ᵐ z ∂(μ).restrict E, U z = V z) : Fourth P E w A V := by
  refine ⟨h.pos,?_⟩
  intro ds hd k
  exact (h.bound ds hd k).mono le_rfl (hv.mono (fun _ hz => by rw [hz]))

end Fourth

theorem iter_int {μ₀ : Measure Ω} (h : ∀ k, Integrable (fun z => U z k) μ₀)
    (ds : List I) (k : I) :
    Integrable (fun z => iter ds (U z) k) μ₀ ∧
    iter ds (fun j => ∫ z, U z j ∂μ₀) k = ∫ z, iter ds (U z) k ∂μ₀ := by
  induction ds generalizing U with
  | nil => exact ⟨h k,rfl⟩
  | cons d ds ih =>
    have he (j) : Integrable (fun z => diff d (U z) j) μ₀ := (h _).sub (h _)
    have hu : diff d (fun j => ∫ z, U z j ∂μ₀) = fun j => ∫ z, diff d (U z) j ∂μ₀ := by
      funext j
      rw [diff,← integral_sub (h _) (h _)]
      rfl
    simp only [iter,hu]
    exact ih he

theorem Fourth.projected (h : Fourth P E w A U)
    (hi : ∀ k, IntegrableOn (fun z => U z k) E μ) :
    TwoLoop.Return.Difference.Fourth.Control (fun k => ∫ z in E, U z k ∂μ) (A*w^4) := by
  intro ds hd k
  obtain ⟨hc,he⟩ := iter_int hi ds k
  have hm := h.bound ds hd k
  have hu : eLpNorm (fun z => iter ds (U z) k) 1 ((μ).restrict E) ≤
      ENNReal.ofReal (price w A ds) := by
    simpa only [Real.norm_eq_abs,Nat.cast_one] using (Major.close (f := fun z =>
      iter ds (U z) k) (by simpa only [Real.norm_eq_abs] using hm) :
        eLpNorm (fun z => iter ds (U z) k) (1:ℕ) ((μ).restrict E) ≤ _)
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [eLpNorm_one_eq_lintegral_enorm] at hu
  rw [integral_norm_eq_lintegral_enorm hc.aestronglyMeasurable]
  have hx := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal hm.1)
  simpa only [price,hd] using hx

end Critical.Trajectory.FirstContact.Outer.Block

