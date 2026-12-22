import PaperAlignment.MajIntegral
import Critical.AnnulusFrozenConditional

/-! Local summands are supported on one ball each. The two
costs are integrals, not uniform bounds on the summands. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ₀" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))


structure BallSeries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (π : Measure Λ) (ρ p : ℝ) (F : Pieces.Tape → ℝ) (a b r : ℝ)
    (Y : Λ → Pieces.Tape → ℝ) (R : Pieces.Tape → ℝ) : Prop where
  measured : Measurable F
  positive : ∀ x, 0 ≤ F x
  joint : Measurable (Function.uncurry Y)
  nonneg : ∀ t x, 0 ≤ Y t x
  ball : ∀ t, ∃ u, Localized (Metric.closedBall u ρ) (Y t)
  first : ∀ t, Integrable (fun x => Y t x ^ p) (tapeLaw W)
  second : ∀ t, Integrable (fun x => Y t x ^ (2*p)) (tapeLaw W)
  error : Measurable R
  error_nn : ∀ x, 0 ≤ R x
  error_int : Integrable (fun x => R x ^ p) (tapeLaw W)
  int_a : Integrable (fun t => moment (tapeLaw W) p (Y t)) π
  int_b : Integrable (fun t => moment (tapeLaw W) (2*p) (Y t)) π
  bound_a : (∫ t, moment (tapeLaw W) p (Y t) ∂π) ≤ a
  bound_b : (∫ t, moment (tapeLaw W) (2*p) (Y t) ∂π) ≤ b
  bound_r : moment (tapeLaw W) p R ≤ r
  major : ∀ᵐ x ∂tapeLaw W, F x ≤ (∫ t, Y t x ∂π) + R x

namespace BallSeries

theorem power (h : BallSeries W π ρ p F a b r Y R) (hp : 2 ≤ p) :
    Integrable (fun x => F x ^ p) μ₀ :=
  dominated_power (by linarith : 1 < p) h.measured h.positive h.joint h.nonneg h.first h.error
    h.error_nn h.error_int h.int_a h.major

theorem cost (h : BallSeries W π ρ p F a b r Y R) (hp : 2 ≤ p) :
    moment μ₀ p F ≤ a + r :=
  (minkowski (by linarith : 1 < p) h.measured h.positive (h.power hp) h.joint h.nonneg h.first
    h.error h.error_nn h.error_int (fun _ => le_rfl) h.int_a h.major).trans
      (add_le_add h.bound_a h.bound_r)

omit [SFinite π] in
theorem smaller (h : BallSeries W π ρ p F a b r Y R) {G : Pieces.Tape → ℝ}
    (hm : Measurable G) (hn : ∀ x, 0 ≤ G x) (hu : ∀ᵐ x ∂μ₀, G x ≤ F x) :
    BallSeries W π ρ p G a b r Y R :=
  { h with
    measured := hm
    positive := hn
    major := (hu.and h.major).mono fun _ hz => hz.1.trans hz.2}

theorem smooth (h : BallSeries W π ρ p F a b r Y R) (hp : 2 ≤ p) (T : Transform W ξ) :
    BallSeries W π ρ p (T.smooth F) a b r (fun t => T.smooth (Y t)) (T.smooth R) := by
  have hc {G : Pieces.Tape → ℝ} {q : ℝ} (hq : 2 ≤ q) (hm : Measurable G)
      (hn : ∀ x, 0 ≤ G x) (hi : Integrable (fun x => G x ^ q) μ₀) :
      Integrable (fun x => T.smooth G x ^ q) μ₀ ∧ moment μ₀ q (T.smooth G) ≤ moment μ₀ q G := by
    have hu := contract (F := G ∘ T.act) hq (hm.comp T.law.measurable)
      (fun _ => hn _) ((T.law.integrable_comp hi.1).mpr hi)
    have he : moment ((μ₀).prod ξ) q (G ∘ T.act) = moment μ₀ q G := by
      unfold moment
      have hx := integral_map T.law.measurable.aemeasurable
        ((hm.pow_const q).aestronglyMeasurable (μ := Measure.map T.act ((μ₀).prod ξ)))
      rw [T.law.map_eq] at hx
      exact congrArg (fun z : ℝ => z^(1/q)) hx.symm
    rwa [he] at hu
  have he (t : Λ) := hc hp (G := Y t) (h.joint.comp measurable_prodMk_left) (h.nonneg t) (h.first t)
  have he' (t : Λ) := hc (by linarith : 2 ≤ 2*p) (G := Y t)
    (h.joint.comp measurable_prodMk_left) (h.nonneg t) (h.second t)
  have hr := hc hp h.error h.error_nn h.error_int
  have hi {q : ℝ} (hi : Integrable (fun t => moment μ₀ q (Y t)) π)
      (hl : ∀ t, moment μ₀ q (T.smooth (Y t)) ≤ moment μ₀ q (Y t)) :
      Integrable (fun t => moment μ₀ q (T.smooth (Y t))) π := by
    refine hi.mono' (moment_meas q (T.smooth_family h.joint)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (moment_nonneg (T.smooth_nn _))]
    exact hl _
  have ha := hi h.int_a (fun t => (he t).2)
  have hb := hi h.int_b (fun t => (he' t).2)
  refine ⟨T.smooth_meas h.measured,T.smooth_nn _,T.smooth_family h.joint,
    fun _ => T.smooth_nn _,fun t => (h.ball t).imp fun _ h => T.smooth_local h,
    fun t => (he t).1,fun t => (he' t).1,T.smooth_meas h.error,T.smooth_nn _,hr.1,
    ha,hb,(integral_mono ha h.int_a fun t => (he t).2).trans h.bound_a,
    (integral_mono hb h.int_b fun t => (he' t).2).trans h.bound_b,hr.2.trans h.bound_r,?_⟩
  let Z (t : Λ) (z : Pieces.Tape × Δ) := Y t (T.act z)
  have hm : Measurable (Function.uncurry Z) :=
    h.joint.comp (measurable_fst.prodMk (T.law.measurable.comp measurable_snd))
  have hiF := square hp h.measured h.positive (h.power hp)
  have hiR := square hp h.error h.error_nn h.error_int
  refine smooth_integral (X := F ∘ T.act) (R := R ∘ T.act) (Y := Z) hp
    (h.measured.comp T.law.measurable) ((T.law.integrable_comp hiF.1).mpr hiF)
    (h.error.comp T.law.measurable) ((T.law.integrable_comp hiR.1).mpr hiR)
    hm (fun _ _ => h.nonneg _ _)
    (fun t => (T.law.integrable_comp (h.first t).1).mpr (h.first t)) ?_ ?_
  · have hh (t) : moment ((μ₀).prod ξ) p (Z t) = moment μ₀ p (Y t) := by
      unfold moment
      have hx := integral_map T.law.measurable.aemeasurable
        (((h.joint.comp measurable_prodMk_left : Measurable (Y t)).pow_const p).aestronglyMeasurable
          (μ := Measure.map T.act ((μ₀).prod ξ)))
      rw [T.law.map_eq] at hx
      exact congrArg (fun z : ℝ => z^(1/p)) hx.symm
    simp_rw [hh]
    exact h.int_a
  · filter_upwards [T.law.quasiMeasurePreserving.ae h.major] with z hz
    simp only [Function.comp_apply,Real.norm_of_nonneg (h.positive _),
      Real.norm_of_nonneg (h.error_nn _)]
    exact hz

end BallSeries
end Critical.Majorant