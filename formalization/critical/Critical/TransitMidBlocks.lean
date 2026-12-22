import Critical.TransitMidGain
import Critical.TransitMidGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelMidBlocksInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem level_velocity_size {κ : ℝ} (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (scale (j+1))) (hb : β/2 ≤ 1) (hm : D₀/scale (j+1) ≤ 1/128)
    (ht : t ∈ Ioo (0:ℝ) 1) (hκ : 0 < κ) (hv : Batch.FastClose κ (j+1) w y)
    (hf : |deriv f t| ≤ Real.exp (8*scale (j+1))) :
    ‖levelVelocity j w y f t‖ ≤ Real.exp (8*scale (j+1)) := by
  have hn := scale_pos (j+1)
  have he : 800 ≤ Real.exp (8*scale (j+1)) := by
    linarith only [d.large,Real.add_one_le_exp (8*scale (j+1))]
  have hh := hv.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [hκ]) hn.le))
  have hg := (coupling_gain e d hb hm ht).2
  have ha := (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [d.large] :
    1 ≤ scale (j+1))).trans hg
  have hk : ‖secondChange w y‖ ≤ 1 := by
    unfold Secant.weight at hh
    exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [d.large] :
      1 ≤ scale (j+1))).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hh)
  simp only [levelVelocity,Prod.norm_def,norm_zero,Real.norm_eq_abs]
  refine max_le (Real.exp_pos _).le (max_le (max_le hf (max_le ?_ ?_)) (Real.exp_pos _).le)
  · linarith only [ha,hh,he]
  exact hk.trans (by linarith only [he])

def MidBlocks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∀ (_ : StandardBorelSpace Ω) (_ : Nonempty Ω), ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.FreeLevel (levelState j w y c t) →
          |deriv c t| ≤ Real.exp (8*scale (j+1)) ∧ ∀ {Y : ℝ},
            Y = -Critical.Budget.a * Seed.View.midway (β/2) (scale (j+1)) ∨
              (∃ n, j ≤ n ∧ n ≤ j+1 ∧ Y = -β*scale n) →
            ∀ (p : g.Shot Y) (h : g.Room (levelInput j w y c t)),
              p.FixedBlock h (levelVelocity j w y c t).2.1

theorem MidBlocks.motions [StandardBorelSpace Ω] [Nonempty Ω] {κ : ℝ}
    (h : MidBlocks W φ m B R κ) (hκ : 0 < κ) :
    MidMotions W φ m B R κ := by
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  refine (h inferInstance inferInstance).mono fun T h => h.mono fun J h D hD => ?_
  filter_upwards [h D hD,hh.eventually (Shot.fixed_blocks W φ m.half B),
    hh.eventually (Link.sufficient D T),hh.eventually (eventually_ge_atTop (128*D))]
    with j hj hv hw hl
  intro w y hend hfast g x a c hpath
  filter_upwards [hj hend hfast g hpath] with t ht hi hp hs
  obtain ⟨hc,hm⟩ := ht hi hp hs
  have hD' : D/scale (j+1) ≤ 1/128 :=
    (div_le_iff₀ (scale_pos _)).mpr (by linarith only [hl])
  refine ⟨level_velocity_size hend hw (by linarith only [q.short]) hD' hi hκ hfast hc,?_⟩
  intro Y hY p h
  exact hv hs p h (hm hY p h)

end Gauge
end Critical.Shield.Method.Vary
