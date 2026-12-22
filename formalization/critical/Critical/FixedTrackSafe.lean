import Critical.MeterRegularCenter

/-! Simultaneous test-scale safety on the closure of a strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedTrackSafeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {x z : State} {i j : ℕ}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



variable {n : ℕ} {Z : ℝ}

theorem still_exclusion (hb : β ≤ 1/100000000) (hz : N ∈ Icc Z (2*Z))
    (hc : Covered W φ m B J R N) (hs : ActiveCenter W φ m B J R N n w)
    (he : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (h : g.Room w) :
    h.Exclusion (g.grid.firstFace (-Critical.Budget.a*Z)) (crudePrice m) := by
  subst A
  obtain ⟨u,⟨L,hu⟩,hf⟩ := (hs.2.and_eventually (hc.near g he hw)).exists
  have hL : max N (n:ℝ) ≤ L := (max_le hu.bottom
    (by linarith only [hu.range.1.2] : (n:ℝ) ≤ -u.1)).trans hu.top
  have hn := le_max_left N (n:ℝ)
  obtain ⟨hi,hj⟩ := g.meter_index hL (by linarith only [hu.short,hn])
  have hex := hf L hu ⟨hi,hj⟩ h
  have h₀ : -Critical.Budget.a*Z ≤ -β*L := by
    unfold Critical.Budget.a
    linarith only [mul_le_mul_of_nonneg_right hb (g.pos.le.trans hL),hu.short,g.pos,hL,hz.2]
  have hle := g.grid.first_le (h₀.trans hj.2)
  exact fun l hl i => hex l (hl.trans_le hle) i

theorem still_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {n : ℕ} {A : ℝ} {w : Input} {g : Gauge W φ m B A},
        ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, g.Room u) → ∀ {Z : ℝ}, N ∈ Icc Z (2*Z) → ∀ (_ : g.Shot (-Critical.Budget.a*Z)) (h : g.Room w),
          (ν₀).real (h.safe (g.grid.firstFace (-Critical.Budget.a*Z)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|] with N hT hK
  intro hh n A w g hs he ha hw Z hz p h
  have hn : N ≤ A := (le_max_left _ _).trans ha.ge
  have hm : A ≤ -w.1 := ha.le.trans hs.2.bottom
  refine h.safe_price p.bound (hK.trans hn) ?_ (still_exclusion hb hz hh hs he ha hw h)
  have hlen : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hm.trans hlen.ge
  have hclip := ht h.data.i ((hT.trans hn).trans hl) h.data.size.strength
  refine hclip.trans (Real.exp_le_exp.mpr ?_)
  rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
  exact mul_le_mul_of_nonpos_left hl (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])

end Gauge
end Critical.Shield.Method.Vary

