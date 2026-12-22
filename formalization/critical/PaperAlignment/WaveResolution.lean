import PaperAlignment.WaveSurvey
import PaperAlignment.WaveRowShift
import PaperAlignment.WaveBareClock

/-! The retained clock is measured on the very course and arc used by
the common off-diagonal and diagonal tests. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

open Single Shield

open Waves

open Method

namespace WaveRow
open Reset Reset.Comparison
variable {j : ℕ} (a : WaveRow φ W j u)

open ProbabilityTheory TwoLoop.Physical

variable {k : ℕ} {p : Record.Point (scale k) a.q.L}


open Vary TwoLoop.Return

theorem clock_normalization (x y : ℝ) : x / (d₀*y) = 2*Real.pi^2*x/y := by
  rw [d₀,one_div,div_eq_mul_inv,mul_inv,inv_inv,div_eq_mul_inv]
  ring

theorem native_clock (w : a.Point k p) :
    physicalClock P p.G (Tilt.course W φ a.m p w.r w.h p.c) w.w.k (-w.w.s) =
    centerClock (a.nativeTensor w) (a.nativeVariance w) := by
  exact clock_normalization (Real.sqrt (a.nativeTensor w).det) (a.nativeVariance w)

def Active (w : a.Point k p) : Prop :=
  w.w.k < w.r.k ∧ -w.w.s ∈ w.r.arc w.w.k

theorem recorded_clock [StandardBorelSpace Ω] [Nonempty Ω]
    {i : ℕ → Cutoff} {b : ℕ → ℝ} {x : ℝ}
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto b atTop (𝓝 x)) :
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      let p := a.q.Mark (i n) (b n) k
      ∃ w : a.Point k p, a.Active w ∧ let y := centerClock (a.nativeTensor w) (a.nativeVariance w)
        1 ≤ y ∧
        |Waves.clock y - 2*Single.beta j*scale k -
          (couplingClock (p.i.y*Real.sqrt p.G.det) - scale k +
           Trajectory.paperCoefficient φ (entries p.G))| ≤ D*scale k^(-δ) := by
  obtain ⟨_,_,_,hd⟩ := a.survey
  obtain ⟨D,δ,hδ,hr⟩ := recorded_waves a.q.hL a.two a.p.ranges.seeds hd a.hr
  have hl := ((a.q.model φ (Seed.copy W 0)).diverges (u := u)).comp hi
  refine ⟨D,δ,hδ,?_⟩
  filter_upwards [hr,a.inside i b x hi hx,
    a.q.numerical φ W u a.p.d a.s a.m a.p.comparison.single a.ha hi hx
      (show Tendsto (fun n => (i n).last) atTop atTop from hl),
    a.q.genuine φ W u a.p.continuation i b x hi hx,
    scale_tendsto.eventually (wave_reference W φ a.m (L:=a.q.L) (B:=a.p.B) a.s.beta)]
    with k h₀ h₁ h₂ h₃ h₄
  filter_upwards [h₁,h₂,h₃] with n hn hn' hgen
  intro p
  let z := a.q.testPoint (i n) (b n) k
  obtain ⟨w⟩ := hn
  obtain ⟨l,hl',hy,hv,hc⟩ := h₀ z w.r w.h w.ht w.hp w.cube (hn' hgen).1.2 w.band
  let y := w.r.onArc hl'.le hy
  have hs : y.s = 2*a.p.d.s.β*scale k := by
    change -(-2*a.p.d.s.β*scale k) = _
    ring
  obtain ⟨v,hv'⟩ := h₄ p w.r w.h w.ht w.hp w.hd y w.cube
  let w' : a.Point k p := ⟨w.r,w.h,w.ht,w.hp,w.hd,y,hs,w.band,w.cube,v,hv'⟩
  have he := a.native_clock w'
  have hu : -w'.w.s = -2*a.p.d.s.β*scale k := neg_neg _
  rw [hu] at he
  refine ⟨w',⟨hl',?_⟩,?_⟩
  · rw [hu]; exact hy
  dsimp only
  rw [← he,← a.hβ]
  exact ⟨hv,hc⟩

theorem row_price {D δ η : ℝ} (hd : η ≤ δ) (k : ℕ) :
    D*scale k^(-δ) ≤ |D| * scale k^(-η) := by
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hd))
    (Real.rpow_nonneg (scale_pos k).le _) (abs_nonneg _)

theorem native_rate [StandardBorelSpace Ω] [Nonempty Ω]
    {i : ℕ → Cutoff} {b : ℕ → ℝ} {x : ℝ}
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto b atTop (𝓝 x)) :
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∃ w : a.Point k (a.q.Mark (i n) (b n) k), a.Active w ∧
        let y := centerClock (a.nativeTensor w) (a.nativeVariance w)
        1 ≤ y ∧
        |Waves.clock y - 2*Single.beta j*scale k - (u+Shape.correction φ)| ≤
          D*scale k^(-δ) := by
  obtain ⟨D,δ,hd,h⟩ := a.recorded_clock hi hx
  obtain ⟨C,γ,hc,h'⟩ := a.bare_clock hi hx
  refine ⟨|D|+|C|,min δ γ,lt_min hd hc,?_⟩
  filter_upwards [h,h'] with k hk hk'
  filter_upwards [hk,hk'] with n hn hn'
  obtain ⟨w,ha,hy,hw⟩ := hn
  refine ⟨w,ha,hy,?_⟩
  dsimp only
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (hw.trans (row_price (min_le_left δ γ) k))
    (hn'.trans (row_price (min_le_right δ γ) k)))

end WaveRow
end Trajectory.Chart
end Critical
