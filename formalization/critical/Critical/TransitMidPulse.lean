import Critical.TransitMidSigned
import Critical.TransitMidTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelMidPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Seed.View

def LevelMotion (g : Gauge W φ m.half B (scale (j+1))) (x : State) (v : Input) : Prop :=
  let Z := midway (β/2) (scale (j+1))
  ‖v‖ ≤ Real.exp (8*scale (j+1)) ∧ ∀ {Y : ℝ},
    Y = -Critical.Budget.a * Z ∨ (∃ n, j ≤ n ∧ n ≤ j+1 ∧ Y = -β*scale n) →
    ∀ (p : g.Shot Y) (h : g.Room (-scale (j+1),x,0)), p.MidMotion h v

theorem LevelMotion.prices {X : ℝ} {v₁ : Input} (hm : g.LevelMotion x v₁)
    (hs : g.FreeLevel x) (hb : β ≤ 1) (ha : Shot.transportStart (β/2) ≤ scale (j+1))
    (hn : Shot.midCap (β/2) ≤ (β/2)*scale (j+1))
    (hl : g.MidSetup X (midway (β/2) (scale (j+1)))) :
    g.MidPrices (midway (β/2) (scale (j+1))) x v₁ := by
  refine ⟨hm.1,?_,?_⟩
  · intro p h F hF
    have hu := hl.middle.interval.2.1.trans hl.middle.interval.2.2
    have hh := (hm.2 (Or.inl rfl) p h).pinned hs.around hl hm.1
      (hs.rare p hu h) ha hn hF
    rwa [show β/2/20 = β/40 by ring] at hh
  intro n h₁ h₂ p h
  have hh : scale (j+1) ≤ 2*scale n := by
    rw [scale_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (scale_mono h₁) (by norm_num)
  have hl : -2*(β/2)*scale (j+1) ≤ -β*scale n := by
    linarith only [mul_le_mul_of_nonneg_left (scale_mono h₂) q.beta.le]
  have hu : -β*scale n ≤ -(β/2)*scale (j+1) := by
    linarith only [mul_le_mul_of_nonneg_left hh q.beta.le]
  have he := (hm.2 (Or.inr ⟨n,h₁,h₂,rfl⟩) p h).scalar hs.around (hs.rare p hu h) ha hn hl
    (by linarith only [hb])
  rwa [show β/2/20 = β/40 by ring] at he

def MidMotions (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.FreeLevel (levelState j w y c t) →
          g.LevelMotion (levelState j w y c t) (levelVelocity j w y c t)


theorem MidMotions.signed {κ : ℝ} (h : MidMotions W φ m B R κ)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (crudePrice m.half + 2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N) :
    MidSigned W φ m B R κ := by
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have hb : β/2 ≤ 1/100000000 := by linarith only [hu]
  refine h.mono fun T h => (h.and_eventually (free_levels hc hcore (2*R))).mono ?_
  rintro J ⟨h,hfree⟩ D hD
  filter_upwards [h D hD,hh.eventually hfree,hh.eventually (midway_setup W φ m.half B hb),
    hh.eventually (eventually_ge_atTop (Shot.transportStart (β/2))),
    hh.eventually (eventually_ge_atTop (Shot.midCap (β/2)/(β/2)))]
    with j hj hv hl ha hn
  intro w y hend hfast g x a c hpath
  filter_upwards [hj hend hfast g hpath] with t ht hi hp
  have hs := hv g (hpath.safe t (Ioo_subset_Icc_self hi)) (hpath.level t (Ioo_subset_Icc_self hi))
  exact (ht hi hp hs).prices hs (by linarith only [hu]) ha
    (((div_le_iff₀ (half_pos q.beta)).mp hn).trans_eq (mul_comm _ _)) (hl g)

end Gauge
end Critical.Shield.Method.Vary
