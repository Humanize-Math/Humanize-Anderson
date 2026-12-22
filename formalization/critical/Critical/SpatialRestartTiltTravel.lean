import Critical.SpatialRestartTiltSpeedAt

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

theorem paid_window {b c : ℕ} {P F J D : ℝ}
    (hn : Wide N) (hs : 0 ≤ σ) (ht : t ≤ u)
    (hu : u - t ≤ H)
    (hf : F ≤ (6400*σ)*cash N r u (b+1) (c+1))
    (hj : J ≤ (20*σ)*cash N r u (b+1) (c+1))
    (hd : D ≤ (300000*σ)*cash N r u (b+2) (c+2))
    (hp : P ≤ F+D*(u-t)+J) :
    P ≤ σ*cash N r u b c / 1000 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hc : 0 ≤ cash N r u (b+2) (c+2) := by unfold cash;positivity
  have h₀ : D*(u-t) ≤ (300000*σ)*cash N r u (b+1) (c+1) := by
    refine (mul_le_mul hd hu (sub_nonneg.mpr ht) (by positivity)).trans_eq ?_
    rw [mul_assoc,mul_comm (cash _ _ _ _ _),cash_scale hn r u (b+1) (c+1)]
  have he := mul_le_mul_of_nonneg_right hn.2.1
    (show 0 ≤ σ*cash N r u (b+1) (c+1) by unfold cash;positivity)
  rw [mul_left_comm (H) σ,cash_scale hn r u b c] at he
  linarith only [he,hp,hf,hj,h₀,show 0 ≤ σ*cash N r u (b+1) (c+1) by unfold cash;positivity]

theorem travel {F : ℕ → ℝ → ℂ}
    (hm : Monotone tick)
    (hi : t ∈ Icc (tick n) (tick (n+1))) (hj : u ∈ Icc (tick a₁) (tick (a₁+1)))
    (hs : t ≤ u) (hn : n ≤ a₁) (hw : 0 < d)
    (hf : Each tick n a₁ t u (fun l x => ∃ c : ℂ, HasDerivAt (F l) c x ∧ d * ‖c‖ ≤ e)) :
    d * ‖F a₁ u‖ ≤ d * ‖F n t‖ + e*(u-t)+d*jumps tick F n a₁ := by
  have he := weighted_integrate (f:=F) (g:=fun j => deriv (F j)) (D:=e) hm hi hj hs hn hw (by
    intro l hl x hx hu
    obtain ⟨c,hc,hd⟩ := hf l hl x hx hu
    dsimp only
    rw [hc.deriv]
    exact ⟨hc,hd⟩)
  have ht := norm_add_le (F a₁ u - F n t) (F n t)
  rw [sub_add_cancel] at ht
  linarith only [he,mul_le_mul_of_nonneg_left ht hw.le]

structure Along (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (a : RealAxis.HeatSymbol) (a₀ a₁ : ℕ) (f N σ r u : ℝ) (L : Coordinates.Kinetic) : Prop where
  rate : Each tick a₀ a₁ r u (fun l t => PathRate μ (Y l) a t)
  cost : Each tick a₀ a₁ r u (fun l t =>
    tiers μ (Y l t) (Origin.root N) (1/Real.sqrt N) (duoScale N σ) r t)
  mean : Each tick a₀ a₁ r u (fun l t => MeanSlice μ (Y l t) N σ r u t L)
  small : Each tick a₀ a₁ r u (fun l t => Smooth μ (Y l t) (radiusTime t) N σ)
  beginAt : Initial μ (Y a₀ r) N σ (radiusTime r)
  turns : Turns μ Y tick a₀ a₁ f N σ

theorem Along.finish [IsProbabilityMeasure μ] (p : Along μ Y tick a a₀ a₁ f N σ r u L)
    (hr : r ≤ u) (hm : Monotone tick)
    (hi : start N r u ∈ Icc (tick n) (tick (n+1))) (hj : u ∈ Icc (tick a₁) (tick (a₁+1)))
    (hn₀ : a₀ ≤ n) (hn₁ : n ≤ a₁) (hn₂ : start N r u = r → n = a₀)
    (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (htiny : Tiny f N)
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
    exact (p.rate _ h₅ _ hz h₆).speed_at h hn hs hl ha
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
theorem locate {t : ℝ} (hn : a₀ ≤ a₁)
    (hi : r ∈ Icc (tick a₀) (tick (a₀+1))) (hlo : r ≤ t) (hhi : t ≤ tick (a₁+1)) :
    ∃ n, t ∈ Icc (tick n) (tick (n+1)) ∧ a₀ ≤ n ∧ n ≤ a₁ ∧ (t=r → n=a₀) := by
  by_cases ht : t = r
  · exact ⟨a₀,ht.symm ▸ hi,le_rfl,hn,fun _ => rfl⟩
  induction a₁,hn using Nat.le_induction with
  | base => exact ⟨a₀,⟨hi.1.trans hlo,hhi⟩,le_rfl,le_rfl,fun _ => rfl⟩
  | succ j hj ih =>
    rcases le_total t (tick (j+1)) with hh|hh
    · obtain ⟨n,h₀,h₁,h₂,h₃⟩ := ih hh
      exact ⟨n,h₀,h₁,h₂.trans (Nat.le_succ _),h₃⟩
    exact ⟨j+1,⟨hh,hhi⟩,hj.trans (Nat.le_succ _),le_rfl,fun he => (ht he).elim⟩

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

