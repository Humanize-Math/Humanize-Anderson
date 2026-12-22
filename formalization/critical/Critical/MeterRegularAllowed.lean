import Critical.MeterRegularCenter
import Critical.ClockDiagonalBudget

/-! A single strict inequality on the canonical mesh implies all
physical velocity constraints in a relative neighborhood. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance baseMeterAllowedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def CenterVelocity (g : Gauge W φ m B A) (w : Input) (a : State) (N c : ℝ) : Prop :=
  ‖direction a‖ ≤ Real.exp (8*A) ∧
  ∀ (p : g.Shot (-N/100)) (h : g.Room w),
    p.Physical h (direction a) (Real.exp (-(2*c*N))/2)

theorem allowed_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hB : 0 < B) (hb : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N → Core W φ m B J R N →
      ∀ {n : ℕ} {A c : ℝ} {w : Input} {g : Gauge W φ m B A} {a : State},
        ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, g.Room u) → c ≤ 1/100 → g.CenterVelocity w a N c →
        ∀ᶠ u in 𝓝[stateBox n] w, a ∈ Allowed W φ m B J R N c n u := by
  filter_upwards [large_tests W φ m B hb,center_safe W φ m J R hb hc,
    safe_diagonal W φ m (J:=J) (R:=R) hb hc,eventually_ge_atTop (100:ℝ),
    eventually_ge_atTop (2*crudePrice m)] with N hl hs ht hn hy
  intro hh hcore n A c w g a h₀ he ha hw hsmall hv
  have hN : N ≤ A := (le_max_left _ _).trans ha.ge
  have hm : A ≤ 2*N :=
    (ha.le.trans h₀.2.bottom).trans (h₀.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun h => h.top.trans h.short))
  have b := hl A ⟨hN,by linarith only [hm,hn]⟩ g
  have p := g.site_shot hB hb hN hm
  have h := hw.self_of_nhds
  have hreg := hs hh h₀ he ha hw p h
  have hp := p.physical_near h (direction a) b hn hN hsmall (hy.trans hN) hw
    hv.1 hreg (hv.2 p h)
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with u hu
  intro L M s hf hM h₁ h₂ hsite hw' p' h'
  have hu' := h₁.le.trans (hsite.top.trans hsite.short)
  have hAM : A ≤ M := by
    rw [ha,← hf]
    exact max_le hM (Nat.floor_le s.pos.le)
  have b' := hl M ⟨hM,by linarith only [hu',hn]⟩ s
  exact ⟨hv.1.trans (Real.exp_le_exp.mpr (by linarith only [hAM])),
    hu hAM (he.trans hf.symm) b' hw' p' h'
      (ht hcore s hf hM h₁.le h₂ hsite p' h')⟩

end Gauge
end Critical.Shield.Method.Vary
