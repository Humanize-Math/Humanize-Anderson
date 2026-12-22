import PaperAlignment.WaveRow
import PaperAlignment.WaveClockWindow

/-! A sufficient condition involving only the deterministic Fourier
coordinates at I on the selected finite records. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

abbrev Point (k : ℕ) (p : Record.Point (scale k) a.q.L) :=
  a.q.Interior φ W a.p.d a.s a.m a.p.B a.J a.A k p

def Good {k : ℕ} {p : Record.Point (scale k) a.q.L}
    (w : a.Point k p) (t D δ : ℝ) : Prop :=
  let v := w.v.fixedVariance (Shield.law P)
  let G := w.v.fixedTensor (Shield.law P)
  let y := 2*Real.pi^2*Real.sqrt G.det/v
  Modes.matrixCube G (1/32) ∧ 1 ≤ y ∧
    |Waves.clock y - 2*Single.beta j*scale k - t| ≤ D*scale k^(-δ)

def Calibrated (t : ℝ) : Prop :=
  ∀ (i : ℕ → Cutoff) (b : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto b atTop (𝓝 x) →
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∃ w : a.Point k (a.q.Mark (i n) (b n) k), a.Good w t D δ

def ComparisonAt {k : ℕ} {p : Record.Point (scale k) a.q.L} (w : a.Point k p) : Prop :=
  let y := recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w
  ∃ K : Space Ω → Fourier, Measurable K ∧
    (supply P).map K = (p.law φ (Seed.copy W 0) : Measure Fourier) ∧
    ∀ l : PAM4D.Grid 4, y.S*(3/2*frequency l) ≤ 1/8 →
      Absolute.err (supply P) (offDiag j k l ∘ K) (w.v.offAt l) ≤ 1/(scale k)^5 ∧
      Absolute.err (supply P) (diag j k l ∘ K) (w.v.measureAt 1 l) ≤ 1/(scale k)^2

def Compared : Prop :=
  ∀ (i : ℕ → Cutoff) (b : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto b atTop (𝓝 x) →
    ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ w : a.Point k (a.q.Mark (i n) (b n) k), a.ComparisonAt w

theorem rate_of_compared [StandardBorelSpace Ω] [Nonempty Ω]
    {t : ℝ} (hc : a.Compared) (ht : a.Calibrated t) (z : ℝ) :
    ThetaRate (Shape.laws φ W u z) (Waves.theta j) t := by
  obtain ⟨i,b,x,hi,hb,hclose⟩ := a.close z
  obtain ⟨D,δ,hd,h⟩ := ht i b x hi hb
  let A := 4*Real.pi^2/Single.beta j
  let R := 2592*(directions.card:ℝ)*3 + |D|
  let s : Waves.Bounds := ⟨9,cost (A+1) 1 1 1,R,δ,δ,
    by norm_num,by unfold R; positivity,hd,hd⟩
  have hr : 2592*(directions.card:ℝ)*3 ≤ s.R := le_add_of_nonneg_right (abs_nonneg _)
  have he := record_priced_test W φ a.m a.q.L a.p.B a.g.moving a.g.profiles s A le_rfl hr
  refine ⟨s.price+s.R,δ,δ,hd,hd,?_⟩
  filter_upwards [h,hclose,hc i b x hi hb,he,clock_window j (D:=D) (t:=t) hd]
    with k hk hl hu hp hw
  obtain ⟨n,⟨w,hG,hy,hc'⟩,hld,hu'⟩ := (hk.and (hl.and hu)).exists
  obtain ⟨K,hK,hρ,hread⟩ := hu' w
  obtain ⟨hlo,hup⟩ := hw hG hy hc'
  have hclock : D*scale k^(-δ) ≤ s.R*s.slow k := by
    have hh : D ≤ s.R := (le_abs_self D).trans (le_add_of_nonneg_left (by positivity))
    have hn := scale_pos k
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Real.rpow_nonneg hn.le (-δ))) s.hR)
  have htest := hp _ w.r w.h w.ht w.hp w.hd w.w w.hw w.v hK hρ hread hlo hup hG
    (hc'.trans hclock) hld
  rw [add_assoc]
  exact s.finite j k t htest

end WaveRow
end Trajectory.Chart
end Critical
