import Critical.TransitArcVisitStable
import Critical.PivotBefore
import Critical.MeterRegularCenter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitAtCenterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open LinearFlow



variable {n : ℕ} {g : Gauge W φ m B A}

theorem visit_at_center (hc : Covered W φ m B J R M) (hM : 0 < M)
    (hs : ActiveCenter W φ m B J R M n w) (he : ⌊A⌋₊ = n) (ha : A = max M (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (h : g.Room w) :
    ∀ᶠ u in 𝓝 w, ∀ {L : ℝ}, Site W φ m B J R M L n u →
      ∀ {y : ℝ}, y ≤ -β*L → g.BeforeShot w y (2*R) ∧
        h.Exclusion (g.grid.firstFace y) (crudePrice m) := by
  subst A
  have ha : max M (n:ℝ) = max M (n:ℝ) := rfl
  filter_upwards [eventually_nhdsWithin_iff.mp (hc.near g he hw),g.before_center hc hM he ha hs.2] with u hu hb L hs' y hy
  have hL : max M (n:ℝ) ≤ L := ha.le.trans ((max_le hs'.bottom
    (by linarith only [hs'.range.1.2] : (n:ℝ) ≤ -u.1)).trans hs'.top)
  have hn : M ≤ max M (n:ℝ) := (le_max_left M (n:ℝ)).trans ha.ge
  obtain ⟨hi,hj⟩ := g.meter_index hL (by linarith only [hs'.short,hn])
  have hex := hu hs'.range L hs' ⟨hi,hj⟩ h
  have hle := g.grid.first_le (hy.trans hj.2)
  exact ⟨fun j hj t ht ht' => hb L hs' j hj t ht (ht'.trans_le hy),
    fun l hl i => hex l (hl.trans_le hle) i⟩

theorem visit_center_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ A in atTop, ∀ {w : Input} {g : Gauge W φ m B A}, A ≤ -w.1 →
      ∀ {y : ℝ} (_p : g.Shot y) (h : g.Room w),
        h.Exclusion (g.grid.firstFace y) (crudePrice m) →
        (ν₀).real (h.safe (g.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|] with A hT hK
  intro w g hm y p h hf
  refine h.safe_price p.bound hK ?_ hf
  have hlen : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hm.trans hlen.ge
  have hclip := ht h.data.i (hT.trans hl) h.data.size.strength
  refine hclip.trans (Real.exp_le_exp.mpr ?_)
  rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
  exact mul_le_mul_of_nonpos_left hl (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])

end Gauge
end Critical.Shield.Method.Vary
