import Critical.TransitArcScalarTemplateChange
import Critical.TransitArcScalarTemplateBase
import Critical.TransitArcScalarFollow
import Critical.TransitArcScalarRun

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

open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}

def plainRemainder (μ : Measure Ω) (V : Channels Ω) (t : ℝ) (k : I) :=
  triangle μ V 0 0 k - (template (base μ V) (radiusTime t) k : ℂ)
def markedRemainder (μ : Measure Ω) (V : Channels Ω) (σ t : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  variation μ V 0 0 k - (σ:ℂ)*templateMark (base μ V) (mark μ V σ) (radiusTime t) L k

def Size (μ : Measure Ω) (V : Channels Ω) (N σ : ℝ) :=
  |base μ V| ≤ 1/Origin.root N^99 ∧ |mark μ V σ| ≤ 1/Origin.root N^25

theorem Size.one (h : Size μ V N σ) (hn : Wide N) :
    |base μ V| ≤ 1 ∧ |mark μ V σ| ≤ 1 := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  exact ⟨h.1.trans ((one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hh)).trans (by norm_num)),h.2.trans ((one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hh)).trans (by norm_num))⟩

structure Comparison (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (a₀ m : ℕ) (N σ r y f : ℝ) : Prop where
  wide : Wide N
  positive : 0 < σ
  tiny : Ordered.Tiny f N
  count : ((Finset.Ico a₀ m).card:ℝ) ≤ N^2/8
  mono : Monotone tick
  first : r ∈ Icc (tick a₀) (tick (a₀+1))
  last : y ∈ Icc (tick m) (tick (m+1))
  index : a₀ ≤ m
  order : r ≤ y
  plain : Price (radiusTime r) (1/Origin.root N^149) (triangle μ (U a₀ r) 0 0)
  marked : Price (radiusTime r) (σ/Origin.root N^147) (variation μ (U a₀ r) 0 0)
  size : Each tick a₀ m r y (fun n t => Size μ (U n t) N σ)
  change : Changes tick a₀ m (fun n t => base μ (U n t)) (fun n t => mark μ (U n t) σ) N
  third : ∀ k, ThirdChanges μ U tick a₀ m (fun _ => Real.exp (-f*N/64))
    (fun _ => Real.exp (-f*N/64)*σ) k

variable (h : Comparison μ U tick a₀ m N σ r y f) (hL : ‖L‖ ≤ 1)

include h hL in
theorem Comparison.turns (k : I) :
    WeightChanges (fun n t => plainRemainder μ (U n t) t k) tick a₀ m
      (fun _ => (Real.exp (-f*N/64)+256/N^9)*1) k ∧
    WeightChanges (fun n t => markedRemainder μ (U n t) σ t L k) tick a₀ m
      (fun _ => (Real.exp (-f*N/64)+256/N^9)*σ) k := by
  have hd (n : ℕ) (hn : n ∈ Finset.Ico a₀ m) :
      let b q := base μ (U q (tick (n+1)))
      let v q := mark μ (U q (tick (n+1))) σ
      let s := radiusTime (tick (n+1))
      |template (b (n+1)) s k - template (b n) s k| ≤ 256*(1/N^9)*weight s k ∧
      |templateMark (b (n+1)) (v (n+1)) s L k - templateMark (b n) (v n) s L k| ≤
        256*(1/N^9)*weight s k := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
    have hz : tick (n+1) ∈ Icc r y :=
      ⟨h.first.2.trans (h.mono (Nat.succ_le_succ hl)),(h.mono hu).trans h.last.1⟩
    obtain ⟨hb,hv⟩ := (h.size n ⟨hl,hu.le⟩ _
      (right_mem_Icc.mpr (h.mono (Nat.le_succ n))) hz).one h.wide
    have hb' := ((h.size (n+1) ⟨hl.trans (Nat.le_succ n),hu⟩ _
      (left_mem_Icc.mpr (h.mono (Nat.le_succ (n+1)))) hz).one h.wide).1
    obtain ⟨h₁,h₂⟩ := h.change n ⟨hl,hu⟩
    exact template_change (pos (tick (n+1))) hL hb' hb hv h₁ h₂ k
  constructor
  · intro n hn
    have ha := scaled_change (X:=triangle μ (U (n+1) (tick (n+1))) 0 0 k)
      (X':=triangle μ (U n (tick (n+1))) 0 0 k) (D:=Real.exp (-f*N/64)) zero_lt_one
      (by rw [mul_one];exact (h.third k n hn).1) (hd n hn).1
    simpa only [Complex.ofReal_one,one_mul,mul_one,div_eq_mul_inv,plainRemainder] using ha
  intro n hn
  have ha := scaled_change h.positive (h.third k n hn).2 (hd n hn).2
  simpa only [div_eq_mul_inv,one_mul,markedRemainder] using ha

end Critical.Tangent.Cubic.Feed.Scalar
