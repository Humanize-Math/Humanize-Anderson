import PaperAlignment.CommonSafeHeat
import PaperAlignment.CommonSafePair
import Critical.TransitArcScalarMidpoint

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}
open Warm (shade)

theorem PairReadings.safe_six (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (ha : NearHeat a (4/(H)^50)) (hv₀ : |mark μ V σ| ≤ 1/(H)^75)
    (hc : ∀ k, coeff a t (-k) = coeff a t k)
    (h : PairReadings μ V N σ r t L) (k : I) :
    PairError μ a V N σ r t L k := by
  let s := radiusTime t
  let b := base μ V
  let v := mark μ V σ
  let X := shifted s b v σ L k
  let Y := central b v σ
  obtain ⟨hb,hk,h₁,h₂,h₃⟩ := read_pairs hn ht k
  have hh : line μ V 0 0 = Y := h.1
  rw [hh] at hb
  obtain ⟨he,hf,hg,hz⟩ := h.2 k
  have hp := pos t
  have hm := he.close hn hs hp hl hb hk
  have hu := hf.close hn hs hp hl hb h₁
  have hv := hg.close hn hs hp hl hb h₂
  have hx := hz.close hn hs hp hl hb h₃
  have hw := (weight_pos hp k).le
  obtain ⟨h₀,h₄⟩ := heat_double a t k
  obtain ⟨h₅,h₆⟩ := ha.safe_double hn t k
  have h₇ := central_close (r:=r) (t:=t) hn hs hb
  have h₉ := safe_shifted hn hs hp hl (central_bound hs hb).1 hv₀ k
  have h₁₀ : ‖Y.2‖ ≤ σ*(1/(H)^74) := by
    simp only [Y,central,v,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hv₀.trans (cheaper hn (by decide))) hs.le
  have h₈ := double_merge hn hs.le hw (hu.safe_cross_bound hn hs.le hw hv h₉ h₉ h₀ h₅)
    (hm.safe_cross_bound hn hs.le hw hm h₉ h₉ h₀ h₅) (hx.safe_cross_bound hn hs.le hw hm h₉ h₉ h₀ h₅)
    (h₇.safe_cross_bound hn hs.le hw hm h₁₀ h₉ h₄ h₆)
  have heq : principal s b v σ L k =
      (main s k:ℂ) • cross X X + (main s k:ℂ) • cross X X +
        ((main s k:ℂ) • cross X X + (main s k:ℂ) • cross X X) +
        ((main s 0:ℂ) • cross Y X + (main s 0:ℂ) • cross Y X) := by
    change (4*(main s k:ℂ)) • cross X X + (2*(main s 0:ℂ)) • cross Y X = _
    rw [show (4:ℂ)=2+2 by norm_num,add_mul,two_mul,two_mul,add_smul,add_smul,add_smul]
  unfold PairError
  dsimp only
  unfold s b v at heq
  rw [heq]
  simp only [sixPairs,hc,hh,two_mul,add_smul]
  exact h₈

theorem MeanSlice.safe_three (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (h : MeanSlice μ V N σ r t t L)
    (ht : ThirdCap μ V N σ r t) (k : I) :
    MeanError μ a V N σ r t L k := by
  obtain ⟨hb,hv⟩ := h.safe_fields hn hs hl ha k
  obtain ⟨hp,hq,hd⟩ := ht k
  obtain ⟨hz,hx⟩ := three_cost hn hs (weight_pos (pos t) k).le hb hv hp hq hd
    (norm_nonneg _) (norm_nonneg _)
  obtain ⟨h₀,h₁⟩ := fields_eq μ V a t σ L k
  constructor
  · rw [h₀,norm_mul]
    exact hz
  intro he
  rw [h₁]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul]
  exact (add_le_add le_rfl (mul_le_mul (kinetic_norm hs (pos t) hl k) he
    (norm_nonneg _) (by positivity))).trans hx

open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}

theorem Midpoint.safe_defect [IsProbabilityMeasure μ] (hn : Wide N) (hs : 0 < σ)
    (hr : r ≤ t) (hl : ‖L‖ ≤ 1) (hu : radiusTime t ≤ 1/N)
    (ha : NearHeat a (4/(H)^50)) (hv₁ : |mark μ V σ| ≤ 1/(H)^75)
    (hc : ∀ k, coeff a t (-k) = coeff a t k)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Midpoint μ V N σ r t L) (k : I) :
    Defect μ a V N σ r t L k := by
  obtain ⟨hp,hm,hq⟩ := h
  have hb := (read_pairs hn ht k).1
  rw [hq.1] at hb
  obtain ⟨hb₀,hv₀⟩ := central_bound hs hb
  have hz : Size μ V N σ := ⟨hb₀,hv₀.trans (cheaper hn (by decide))⟩
  have hd := third_cap hn hs.le hr ht
  obtain ⟨hg,hv⟩ := hp.rates hn hs hz hd hq.1 a
  exact defect_of_rates hn hs hl hu hz hg hv k (hm.safe_three hn hs.le hl ha hd k)
    (hq.safe_six hn hs hl ht ha hv₁ hc k)

theorem Comparison.safe_motion [IsProbabilityMeasure μ]
    (h : Comparison μ U tick a₀ m N σ r y f)
    (hq : Directions Q tick a₀ m N r y)
    (ha : NearHeat a (4/(H)^50))
    (hv₁ : Each tick a₀ m r y (fun n t => |mark μ (U n t) σ| ≤ 1/(H)^75))
    (hc : ∀ t k, coeff a t (-k) = coeff a t k)
    (hs : radiusTime y ≤ 1/N)
    (ht : Each tick a₀ m r y (fun n t =>
      Ordered.tiers μ (U n t) (H) (1/Real.sqrt N) (duoScale N σ) r t))
    (hb : Each tick a₀ m r y (fun n t => Loops μ a t (U n)))
    (hf : Each tick a₀ m r y (fun n t => ∀ k, SplitSpeed μ a (U n) N σ r t k))
    (hm : Each tick a₀ m r y (fun n t => Midpoint μ (U n t) N σ r t (Q n t))) :
    Each tick a₀ m r y (fun n t => Tracked μ (U n t) N σ r t (Q n t)) := by
  apply h.moving hq
  intro n hn t ht' hu
  obtain ⟨D,hd,hD⟩ := hq.rate n hn t ht' hu
  have hl := hq.small n hn t ht' hu
  have he := (hm n hn t ht' hu).safe_defect h.wide h.positive hu.1 hl
    ((earlier_radius hu.2).trans hs) ha (hv₁ n hn t ht' hu) (hc t) (ht n hn t ht' hu)
  exact motion_control h.wide h.positive (hb n hn t ht' hu) (hf n hn t ht' hu)
    he (h.size n hn t ht' hu).1 hd hD
end Critical.Tangent.Cubic.Feed.Scalar
