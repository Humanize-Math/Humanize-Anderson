import Critical.TransitMidBlocks
import Critical.TransitMidBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelMidNaturalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




namespace Shot
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {s₁ : Gauge W φ m B A} {w₁ : Input} {Y C U : ℝ} {v₁ : State}

def NaturalBlock (p : s₁.Shot Y) (h : s₁.Room w₁) (C U : ℝ) (v : State) : Prop :=
  ∃ (a D : ℝ) (Γ I : Type) (_ : MeasurableSpace Γ)
    (d : h.GridMotion (s₁.grid.firstFace Y) Γ I),
    NaturalBudget A C U v.1 a D ∧
    p.blockNorm h a (fixedColumn a w₁.2.1.2.1 v) (d.response (s₁.grid.firstFace Y)) ≤
      ENNReal.ofReal D

theorem NaturalBlock.fixed {p : s₁.Shot Y} {h : s₁.Room w₁}
    (b : p.NaturalBlock h C U v₁)
    (hs : ∀ {v a D}, NaturalBudget A C U v a D →
      |v| ≤ Real.exp (8*A) ∧ D ≤ Real.exp (-(8000000*β)*A)) :
    |v₁.1| ≤ Real.exp (8*A) ∧ p.FixedBlock h v₁ := by
  obtain ⟨a,D,Γ,I,mi,d,hn,hd⟩ := b
  obtain ⟨he,hc⟩ := hs hn
  exact ⟨he,a,(Real.exp_pos _).trans_le hn.1,Γ,I,mi,d,hd.trans (ENNReal.ofReal_le_ofReal hc)⟩

end Shot

def naturalSize (n : ℕ) (w y : Record.Box) :=
  ‖secondChange w y‖ + |firstChange n w y|/scale n

theorem naturalSize_bound {n : ℕ} (hn : 1 ≤ scale n) :
    0 ≤ naturalSize n w y ∧
    naturalSize n w y ≤ Secant.weight (scale n) (firstChange n w y) (secondChange w y) := by
  have hp := zero_lt_one.trans_le hn
  unfold naturalSize Secant.weight
  refine ⟨by positivity,?_⟩
  rw [add_comm]
  exact add_le_add (div_le_self (abs_nonneg _) hn)
    (le_mul_of_one_le_left (norm_nonneg _) hn)

def NaturalTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R κ : ℝ) : Prop :=
  ∀ (_ : StandardBorelSpace Ω) (_ : Nonempty Ω), ∃ᶠ T : ℝ in atTop, ∃ᶠ J : ℝ in atTop, ∀ D > (0:ℝ), ∃ C ≥ (1:ℝ),
    ∀ᶠ j in atTop, ∀ {w y : Record.Box}, Ends (β/2) D (j+1) w y →
      Batch.FastClose κ (j+1) w y →
      ∀ (g : Gauge W φ m.half B (scale (j+1))) {x a : ℝ} {c : ℝ → ℝ},
        g.LevelPath J R T w y x a c →
        ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → g.LevelPoint w y c t →
          g.FreeLevel (levelState j w y c t) →
          ∀ {Y : ℝ},
            Y = -Critical.Budget.a * Seed.View.midway (β/2) (scale (j+1)) ∨
              (∃ n, j ≤ n ∧ n ≤ j+1 ∧ Y = -β*scale n) →
            ∀ (p : g.Shot Y) (h : g.Room (levelInput j w y c t)),
              p.NaturalBlock h C (naturalSize (j+1) w y) (levelVelocity j w y c t).2.1


theorem NaturalTests.blocks {κ : ℝ} (h : NaturalTests W φ m B R κ)
    (hκ : 8000000*(β/2) < 3*κ) : MidBlocks W φ m B R κ := by
  intro inst hn
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  refine (h inst hn).mono fun T h => h.mono fun J h D hD => ?_
  obtain ⟨C,hC,h⟩ := h D hD
  filter_upwards [h,hh.eventually (natural_limit (half_pos q.beta) hκ hC),
    hh.eventually (eventually_ge_atTop (1:ℝ))] with j hj hv hl
  intro w y hend hfast g x a c hpath
  obtain ⟨h₁,h₂⟩ := naturalSize_bound (w := w) (y := y) hl
  filter_upwards [hj hend hfast g hpath] with t ht hi hp hs
  have he {Y : ℝ} (hY : Y = -Critical.Budget.a * Seed.View.midway (β/2) (scale (j+1)) ∨
      (∃ n, j ≤ n ∧ n ≤ j+1 ∧ Y = -β*scale n))
      (p : g.Shot Y) (hw : g.Room (levelInput j w y c t)) :=
    (ht hi hp hs hY p hw).fixed (fun h => hv h₁ (h₂.trans hfast) h)
  refine ⟨?_,fun hY p hw => (he hY p hw).2⟩
  have ha : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  have hb : 2*scale j ≤ 2*scale (j+1) :=
    mul_le_mul_of_nonneg_left (scale_mono (Nat.le_succ j)) (by norm_num)
  obtain ⟨hk,hy⟩ := g.meter_index ha hb
  exact (he (Y := -(β/2)*(2*scale j)) (Or.inr ⟨j,le_rfl,Nat.le_succ _,by ring⟩)
    (show g.Shot (-(β/2)*(2*scale j)) from ⟨hk,hy⟩) hs.around.self_of_nhds).1

end Gauge
end Critical.Shield.Method.Vary
