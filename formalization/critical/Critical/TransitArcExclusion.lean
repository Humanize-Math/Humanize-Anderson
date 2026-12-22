import Critical.TransitArcSite
import Critical.ClockDiagonalBudget
import Critical.MeterHalfCoverage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripExclusionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


theorem Visit.excluded (h : Visit W φ m B J V N M L n a b w) (hi : w.1 ∈ Ioo a b)
    (hn : 6 ≤ N) (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ)
    (hc : Core W φ m.half B J V (N/3)) (g : Gauge W φ m.half B (-w.1))
    (z : Station W φ m B γ N n) (hu : z.gauge.Room w) :
    hu.Exclusion (z.gauge.grid.firstFace (-γ*N)) (crudePrice m.half) := by
  obtain ⟨hl,hr,_⟩ := h.open_range hi
  have hp := (le_max_right M (n:ℝ)).trans_lt hl
  have hf : ⌊-w.1⌋₊ = ⌊(n:ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    exact (Nat.floor_eq_iff g.pos.le).mpr ⟨hp.le,hr⟩
  have hy : -γ*N ≤ -d.s.β*L := by
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ N by linarith only [hn]),
      mul_le_mul_of_nonneg_left h.high s.beta.le]
  have hw : -γ*N ≤ -(d.s.β/2)*(-w.1) := by
    have hu' := (h.open_range hi).2.2
    linarith only [hy,mul_le_mul_of_nonneg_left hu'.le s.beta.le,mul_pos s.beta g.pos]
  refine hc z.gauge (h.scale_range hn).1 hu g hp.le hf h.current.safe z.shot hw ?_
  intro i hi' t ht ht'
  exact (h.current.early g i hi' t ht (ht'.trans hy)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hv]) (g.sample w.2.1).i.variance_pos.le)

theorem visit_safe (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hv : 0 ≤ V) (hb : 4*d.s.β ≤ γ) :
    ∀ᶠ N in atTop, ∀ {M L a b : ℝ} {n : ℕ} {w : Input},
      Visit W φ m B J V N M L n a b w → w.1 ∈ Ioo a b →
      ∀ (z : Station W φ m B γ N n) (hu : z.gauge.Room w),
        (ν₀).real (hu.safe (z.gauge.grid.firstFace (-γ*N)))ᶜ ≤
          Real.exp (-(crudePrice m.half+2)*(n:ℝ)) := by
  obtain ⟨T,ht⟩ := hclip
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hc.and (hg.and
    ((eventually_ge_atTop T).and (eventually_ge_atTop |s.half.setup.loss.K|))))
  filter_upwards [eventually_ge_atTop (6:ℝ),eventually_ge_atTop (3*U)]
    with N hn hN M L a b n w h hi z hu
  have h₀ : U ≤ N/3 := by linarith only [hN]
  have h₁ := h₀.trans (h.scale_range hn).1
  have h₂ := h.lengths.2.2.1
  obtain ⟨g⟩ := (hU _ (h₁.trans h₂)).2.1
  have he := h.excluded hi hn hv hb (hU _ h₀).1 g z hu
  obtain ⟨hT,hK⟩ := (hU _ h₁).2.2
  refine hu.safe_price z.shot.bound hK ?_ he
  have hl : hu.data.i.length = -w.1 := record_length hu.pos w.2.1
  refine (ht hu.data.i (hT.trans (h₂.trans hl.ge)) hu.data.size.strength).trans
    (Real.exp_le_exp.mpr ?_)
  rw [show crudePrice m.half+2+1 = crudePrice m.half+3 by ring]
  exact mul_le_mul_of_nonpos_left (h₂.trans hl.ge)
    (by linarith only [crudePrice_ge m.half,abs_nonneg m.half.badRate])

end Batch
end Critical.Shield.Method.Vary
