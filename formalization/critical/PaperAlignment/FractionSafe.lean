import Critical.OriginFieldRamp
import Critical.AnnulusConstantSmall

/-! Safety only up to the fixed fraction. Density at the right endpoint
keeps the original grid, so no later cap or neighbouring mesh is used. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fractionCoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Reset (IncomingFacts)
variable {v : Gauge W φ m B M} {x : State}


def FractionSafe (s : Gauge W φ m B A) (w : Input) : Prop :=
  ∀ {y : ℝ}, y ≤ -A/100 → ∀ (_ : s.Shot y) (h : s.Room w),
    (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A)

theorem fraction_exclusion (hc : Core W φ m B (2*J) (4*R) N)
    (hg : ∀ M ≥ N, Nonempty (Gauge W φ m B M))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : 0 < J) (hn : 64*(2*J) < N)
    (hr : 0 < R) (hu : β ≤ 1/100000000) (hp : w ∈ Plate β J A)
    (hv : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hlow : N ≤ A) (hA : 1 ≤ A) (hy : y ≤ -A/100) (r : s.Shot y) (h : s.Room w) :
    h.Exclusion (s.grid.firstFace y) (crudePrice m) := by
  refine h.exclusion_limit r.bound ?_
  refine (dense_modes hw hj (hn.trans_le hlow) (by positivity) hp hv).mono ?_
  rintro u ⟨d,hl,hf,hs,hh⟩
  obtain ⟨g⟩ := hg _ (hlow.trans hl)
  have he : y < -β*(-u.1) := by
    have hl' : -u.1 ≤ A+1 := by
      have h₀ := Nat.lt_floor_add_one (-u.1)
      rw [hf] at h₀
      exact h₀.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hl' q.beta.le,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,hA,hy]
  have hq : Through (g.sample u.2.1) P y (4*R) := by
    apply (s.through g _ hl hf he).mp
    rw [show 4*R = 2*(2*R) by ring]
    exact fun i hi z hz ht => hh i hi z hz (ht.trans hy)
  exact ⟨d,hc s hlow d g hl hf hs r he.le hq⟩

theorem fraction_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B (2*J) (2*R) N →
      ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A}, N ≤ A →
      (∀ᶠ u in 𝓝 w, s.Room u) → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → s.FractionSafe w := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|,
    eventually_ge_atTop (1:ℝ)] with N hT hK h₁
  intro hh A w s hn hw hp hv y hy p h
  have hm := hp.1
  have hcore : Core W φ m B (2*J) (4*R) N := by
    rw [show 4*R = 2*(2*R) by ring]
    exact hh.core
  have he := fraction_exclusion hcore hh.grids hw (by linarith only [hh.positive]) hh.long
    (by linarith only [hh.large]) hu hp hv hn (h₁.trans hn) hy p h
  refine h.safe_price p.bound (hK.trans hn) ?_ he
  have hlen : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hm.trans hlen.ge
  have hclip := ht h.data.i ((hT.trans hn).trans hl) h.data.size.strength
  refine hclip.trans (Real.exp_le_exp.mpr ?_)
  rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
  exact mul_le_mul_of_nonpos_left hl (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])

namespace Shot
theorem fraction_calibration (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (_hu : β ≤ 1/100000000) (_hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {n : ℕ} {A y : ℝ} {w : Input} {s : Gauge W φ m B A},
        s.FractionSafe w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, s.Room u) → A ≤ 2*N → y ≤ -A/100 →
        ∀ (_ : s.Shot y) (h : s.Room w),
          (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
  exact Eventually.of_forall fun _ _ _ _ _ _ _ hs _ _ _ _ hy => hs hy

end Shot
end Gauge
end Critical.Shield.Method.Vary
