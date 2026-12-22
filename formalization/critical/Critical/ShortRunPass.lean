import Critical.ShortRunCover
import Critical.ShortRunShift

/-! From the spatial moment estimates on the actual run to all
the estimates used by the short characteristic-function test. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


open Alarm ShortAt

structure ShortThresholds {β : ℝ} (s : Setup β) (v : BoxScale) (t N : ℝ) : Prop where
  inside : t ≤ 1
  top : N^(1/50:ℝ) * Real.exp (-t*N) < Real.exp (-β*N)
  small : 10*β ≤ 1
  quiet : ShortCost s N
  price : v.Budget β N
  remote : ∀ k : ℕ, (k:ℝ) ≤ s.loss.K*N →
    Payment (k:ℝ) s.potential s.δ v.K v.c N

theorem short_thresholds {β t : ℝ} (s : Setup β) (v : BoxScale)
    (ht : 50*β < t) (hu : t < 1) :
    ∀ᶠ N in atTop, ShortThresholds s v t N := by
  filter_upwards [Mesh.short_top (by linarith only [s.beta,ht] : β < t),eventually_short_cost s,
    v.eventual s.beta,eventual_payment s.loss.K s.potential s.δ v.K v.rate] with N h₁ h₂ h₃ h₄
  exact ⟨hu.le,h₁,by linarith only [s.beta,ht,hu],h₂,h₃,h₄⟩

def ShortChecks (v : BoxScale) (z : Record.Box) {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) : Prop :=
  ∀ k l, k ≤ l → ∀ (hk : r.Holds w k) (hl : r.Holds ((scale j)^(1/50:ℝ)*w) l),
    Nonempty ((m.shortObservation W φ d q p h hv ha r hp hw hk).BoxTests
      (m.shortObservation W φ d q p h hv ha r hp
        (mul_pos (Real.rpow_pos_of_pos (scale_pos j) _) hw) hl) hw h₁ z v)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem short_expansion {v : BoxScale} {t : ℝ} {z : Record.Box}
    (hm : MovingProbes m) (hk : Enough q.δ v.K)
    (hs : ShortThresholds q.setup v t (scale j))
    (h₁ : Real.exp (-t*scale j) ≤ 1)
    (he : m.ShortChecks W φ d q p h hv ha r hp v z (Real.exp_pos _) h₁) :
    Nonempty (ExpansionData (experiment W φ d q m p h hv ha r hp)
      (Real.exp_pos _) h₁ z q.setup.loss q.δ q.setup.potential v.K v.ρ) := by
  obtain ⟨k,l,ho,hk',hl⟩ := r.short_both h.layers.1.hl h.layers.1.hb hp.hn
    h.layers.1.low hs.inside hs.top
  obtain ⟨data⟩ := he k l ho hk' hl
  have hc := m.experiment_quiet W φ d q p h hv ha r hp hs.quiet (Real.exp_pos _) ho hk' hl
  have hl' : Real.exp (-(scale j)) ≤ Real.exp (-t*scale j) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hs.inside (scale_pos j).le])
  exact data.expansion hc hs.price hk (m.experiment_real W φ d q p h hv ha r hp _ _)
    hl' (hs.remote r.k r.count)
    (m.experiment_shift W φ d q p h hv ha r hp hm) q.setup.loss r.count
    (m.experiment_sites W φ d q p h hv ha r hp hs.small)

end Critical.Shield.Method
