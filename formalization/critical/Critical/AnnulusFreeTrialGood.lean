import Critical.AnnulusFreeTrialSamples
import Critical.AnnulusFreeCrudeGood

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialMomentGoodFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel


variable {h} {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

private theorem trial_gain {δ θ g : ℝ} (hd : 0 < δ) (ht : 0 < θ) (ht' : θ ≤ δ)
    (hN : 2 ≤ N) (ha : N ≤ A) (ha' : A ≤ 2*N) (hg : 0 ≤ g)
    (hc : Real.exp (4*κ) ≤ N^(δ/2)) :
    Real.exp (4*κ)*(g*(gradientSize A θ)^3) ≤ g*N^δ := by
  have hn : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn
  have hA := hp.trans_le ha
  have hi : A ≤ N^2 := ha'.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hN hp.le)
  have he : (gradientSize A θ)^3 ≤ N^(δ/2) := by
    unfold gradientSize Tangent.FreeSum.localCap
    rw [←Real.rpow_mul_natCast hA.le]
    refine (Real.rpow_le_rpow hA.le hi (by positivity)).trans ?_
    rw [←Real.rpow_natCast_mul hp.le]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    push_cast
    linarith only [ht',hd]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hg
  have h₀ : 0 ≤ gradientSize A θ := by unfold gradientSize Tangent.FreeSum.localCap; positivity
  refine (mul_le_mul hc he (pow_nonneg h₀ 3) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add hp,add_halves]

theorem trial_good {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
    ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u) {t : ℝ} (y : s.Shot t),
      t ≤ -A/100 → w ∈ Plate β J A → 0 < w.2.1.2.1 → 1 ≤ w.2.1.2.1*A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      let h := hw.self_of_nhds
      h.data.i.ε * φ.radius ≤ Real.exp t →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
          h.LocalJump n k z (h.contact y.bound y.arc) κ (Real.exp t) (w.2.1.2.1*N^δ) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (trial_samples g hB family hT hh hδ hβ hgauge)] with R hj
  filter_upwards [hj] with J hdata
  intro δ hd
  let θ := min δ 1
  have hθ : 0 < θ := lt_min hd zero_lt_one
  obtain ⟨C,c,hC,hc,h₀⟩ := hdata hθ (min_le_right _ _)
  have hk : 0 < c/8 := by positivity
  refine ⟨c/8,hk,?_⟩
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (h₀.and (gradient_budget q.setup φ hk hθ C 1))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (100:ℝ),
    (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).eventually
      (eventually_ge_atTop (Real.exp (4*(c/8))))] with N hn hN hex
  intro A ha ha' s w hw t y hy hP hg hg' hrun h hε k
  obtain ⟨ht',_,_,_,hG,_,hcol,_⟩ := hT' A (hn.trans ha)
  obtain ⟨E,hE,hμ,hz⟩ := ht' hw y.bound y.arc hy hP hg' hrun hε
  refine ⟨E,hE,hμ,?_⟩
  intro n hn₀
  letI : NeZero n := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hn₀)⟩
  have hu₀ : Real.exp t ≤ 1/2 := by
    refine (Real.exp_le_exp.mpr hy).trans ?_
    rw [neg_div,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hN,ha,Real.add_one_le_exp (A/100)])
  have hu₁ : (h.contact y.bound y.arc).S = (Real.exp t)^2 := by
    change (Real.exp (-(-t)))^2 = _
    rw [neg_neg]
  have hu₂ : Real.sqrt (s.grid.t k) ≤ Real.exp t := by
    apply (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (s.grid.pos _))).mp
    simpa only [k,Mesh.logPoint,min_eq_left y.bound] using y.arc.1
  have hr := Real.exp_pos t
  have hs := hu₂.trans (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 2))
  filter_upwards [hz n hn₀,ae_restrict_mem (h.safe_meas y.bound),ae_restrict_of_ae
    (h.local_jump n y.bound)] with z hz' hsafe hjump he
  obtain ⟨hcharge⟩ := (hz' he).charges y.bound hr hu₀ hu₁ hs hε hc hg.le hC hG hcol
  exact (hjump hsafe _ hk hr hu₁ (mul_nonneg hg.le (pow_nonneg hG 3)) hcharge).mono
    (trial_gain hd hθ (min_le_left _ _) (by linarith only [hN]) ha ha' hg.le hex)

end Room
end Gauge
end Critical.Shield.Method.Vary
