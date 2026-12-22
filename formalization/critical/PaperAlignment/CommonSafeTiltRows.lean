import Critical.SpatialRestartTiltRead
import PaperAlignment.CommonSafeTilt

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
open Ordered (tiers Tiny)
open Set
variable {m : I} {tick : ℕ → ℝ} {a₀ a₁ n : ℕ} {f : ℝ}


theorem Along.safe_finish [IsProbabilityMeasure μ] (p : Along μ Y tick a a₀ a₁ f N σ r u L)
    (hr : r ≤ u) (hm : Monotone tick)
    (hi : start N r u ∈ Icc (tick n) (tick (n+1))) (hj : u ∈ Icc (tick a₁) (tick (a₁+1)))
    (hn₀ : a₀ ≤ n) (hn₁ : n ≤ a₁) (hn₂ : start N r u = r → n = a₀)
    (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (htiny : Tiny f N)
    (hc : ((Finset.Ico a₀ a₁).card:ℝ) ≤ N^2/8)
    (h : Layout k i j l m) :
    let V := Y a₁ u
    shade (radiusTime u) k * ‖plainError μ V i j l m‖ ≤ plainSlice N r u / 1000 ∧
    shade (radiusTime u) k * ‖markedError μ V (radiusTime u) σ L k i j l m‖ ≤
      σ * markedSlice N r u / 1000 := by
  intro V
  let t₀ := start N r u
  obtain ⟨ht,hu,hv⟩ := start_le hn hr
  have hi' : n ∈ Icc a₀ a₁ := ⟨hn₀,hn₁⟩
  have hi'' : t₀ ∈ Icc r u := ⟨ht,hu⟩
  have h₀ := starting hn hs hl rfl hu h.toShape (p.small n hi' _ hi hi'')
    (p.cost n hi' _ hi hi'') (by
      intro he
      rw [hn₂ he,he]
      exact p.beginAt)
  have h₁ := p.turns.sum hm hj.1 hn₀ h.toShape hs hl hn htiny hc (r:=r)
  let F := fun l₀ z => plainError μ (Y l₀ z) i j l m
  let G := fun l₀ z => markedError μ (Y l₀ z) (radiusTime z) σ L k i j l m
  let d := shade (radiusTime u) k
  have hd : 0 < d := shade_pos _ _
  have h₂ : Each tick n a₁ t₀ u (fun l z => ∃ b c : ℂ,
      HasDerivAt (F l) b z ∧ HasDerivAt (G l) c z ∧
      d*‖b‖ ≤ 300000*cash N r u 179 88 ∧ d*‖c‖ ≤ (300000*σ)*cash N r u 120 66) := by
    intro a₃ h₃ z hz h₄
    have h₅ : a₃ ∈ Icc a₀ a₁ := ⟨hn₀.trans h₃.1,h₃.2⟩
    have h₆ : z ∈ Icc r u := ⟨ht.trans h₄.1,h₄.2⟩
    exact (p.rate _ h₅ _ hz h₆).safe_speed_at h hn hs hl ha
      (le_trans (sub_le_sub_left h₄.1 _) hv) h₆.1 h₆.2 (p.mean _ h₅ _ hz h₆)
      (p.small _ h₅ _ hz h₆) (p.cost _ h₅ _ hz h₆)
  constructor
  · have h₃ := travel (F:=F) (e:=300000*cash N r u 179 88) hm hi hj hu hn₁ hd (by
      intro l h₄ z hz h₅
      obtain ⟨b,_,h₆,_,h₇,_⟩ := h₂ l h₄ z hz h₅
      exact ⟨b,h₆,h₇⟩)
    have hh : 0 < H := by linarith only [hn.2.1]
    change d * ‖F a₁ u‖ ≤ cash N r u 177 86 / 1000
    rw [← one_mul (cash _ _ _ _ _)]
    refine paid_window (b:=177) (c:=86) (r:=r) hn zero_le_one hu hv ?_ ?_ ?_ h₃
    · rw [mul_one]
      exact h₀.1
    · rw [mul_one]
      exact h₁.1.trans (mul_le_mul_of_nonneg_right (by norm_num)
          (by unfold cash;positivity))
    rw [mul_one]
  have h₃ := travel (F:=G) (e:=(300000*σ)*cash N r u 120 66) hm hi hj hu hn₁ hd (by
    intro l h₄ z hz h₅
    obtain ⟨_,c,_,h₆,_,h₇⟩ := h₂ l h₄ z hz h₅
    exact ⟨c,h₆,h₇⟩)
  exact paid_window (b:=118) (c:=64) (r:=r) hn hs hu hv h₀.2 h₁.2 le_rfl h₃
theorem Along.safe_read [IsProbabilityMeasure μ] (p : Along μ Y tick a a₀ a₁ f N σ r u L)
    (hr : r ≤ u) (hm : Monotone tick)
    (hi : start N r u ∈ Icc (tick n) (tick (n+1))) (hj : u ∈ Icc (tick a₁) (tick (a₁+1)))
    (hn₀ : a₀ ≤ n) (hn₁ : n ≤ a₁) (hn₂ : start N r u = r → n = a₀)
    (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (htiny : Tiny f N)
    (hc : ((Finset.Ico a₀ a₁).card:ℝ) ≤ N^2/8)
    (he : Flipped μ (Y a₁ u))
    (hv : ∀ᵐ z ∂μ, conj ((Y a₁ u 0 0).value z) = (Y a₁ u 0 0).value z)
    (ht : ∀ᵐ z ∂μ, conj ((Y a₁ u 0 0).tangent z) = (Y a₁ u 0 0).tangent z) :
    PairReadings μ (Y a₁ u) N σ r u L := by
  let V := Y a₁ u
  let b := base μ V
  let v := mark μ V σ
  have h₀ := center_eq (V:=V) hs hv ht
  refine ⟨h₀,?_⟩
  intro k
  have h₁ : port μ V 0 0 0 0 = central b v σ := h₀
  have h₂ {i j l m : I} (h : Layout k i j l m)
      (hsym : port μ V (-i) (-j) (-l) (-m) = port μ V i j l m) :
      Approximates (radiusTime u) N σ r u k (port μ V i j l m)
        (shifted (radiusTime u) b v σ L k) := by
    have h₃ := p.safe_finish hr hm hi hj hn₀ hn₁ hn₂ hn hs.le hl ha htiny hc h
    change shade (radiusTime u) k * ‖plainError μ V i j l m‖ ≤ _ ∧
      shade (radiusTime u) k * ‖markedError μ V (radiusTime u) σ L k i j l m‖ ≤ _ at h₃
    rw [plainError,markedError,h₁,hsym] at h₃
    exact close hn hs.le hl h₃.1 h₃.2
  obtain ⟨h₄,h₅,h₆,h₇⟩ := he.reverse k
  exact ⟨h₂ (.row k) h₄,h₂ (.left k) h₅,h₂ (.right k) h₆,h₂ (.offset k) h₇⟩
end Tilt
end Critical.Tangent.Cubic.Feed.Scalar
