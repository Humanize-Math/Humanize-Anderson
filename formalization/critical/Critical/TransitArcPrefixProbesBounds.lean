import Critical.TransitArcLoopWindow
import Critical.TransitArcLoopWindows
import Critical.TransitArcLoopFoldWindows
import Critical.TransitArcPrefixProbes
import Critical.TransitArcPrefixRowBounds
import Critical.TransitArcSourceWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcProbesBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N




variable {x y : State} {i : Cutoff}


variable {D₀ : ℝ} {g : Gauge W φ m.half B (scale j)}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem probe_switch_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C f : ℝ) (hp : m.Profiles)
    (hu : γ ≤ 1) (hs : 0 < f) (hs' : f ≤ γ/32) :
    ∀ᶠ M in atTop, Room.TurnLaw W φ m B f C M ∧ Room.BackLaw W φ m B f C M := by
  obtain ⟨D₁,hm⟩ := Room.match_laws W φ m B C hp
  have hb : 8*f < 3*γ/4 := by linarith only [hs,hs']
  have hb' : 8*(2*f) < 3*γ/4 := by linarith only [hs,hs']
  filter_upwards [hm,Room.tight_switch_laws W φ m B D₁ hu hp hs hb,
    Room.sparse_turn_laws W φ m B D₁ hu hs hb',Room.switch_laws W φ m B D₁ hu hp hs hb,
    Room.signal_switch_laws W φ m B D₁ hu hp hs hb] with A he hf hg hk hl
  exact ⟨⟨D₁,he,hf,hg⟩,D₁,he,hk,hl⟩

def PrefixProbesBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B γ R T δ ξ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∀ᶠ J in atTop, ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ f : ℝ, 0 < f ∧ f ≤ d.s.β/2/32 ∧ 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧
    ∀ᶠ j in atTop, ∀ {N : ℝ}, N ≤ scale j → scale j ≤ 2*N →
    ∀ g : Gauge W φ m.half B (scale j), ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
      0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
      g.PrefixProbesCosts R T p z (-γ*N) N δ ξ J C₁ α₁ f



theorem PrefixProbesBounds.row (h : PrefixProbesBounds W φ m B γ R T δ ξ)
    (hfamily : Family m.half) (htiny : d.s.β ≤ 1/100000000)
    (hγ : 2*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (ht : 0 < T) (hd : δ < 1/200) (hd₀ : 0 ≤ δ)
    (hterm : TerminalWindows W φ m.half B R T κ)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hR : 0 ≤ R) :
    PrefixRowBounds W φ m B γ R T δ ξ := by
  intro D₀ h₀
  obtain ⟨C,hC,hshort⟩ := hterm D₀ h₀
  have hb : d.s.β/2 ≤ 1/100000000 := (half_le_self s.beta.le).trans htiny
  have hp := half_pos s.beta
  filter_upwards [h D₀ h₀,eventually_gt_atTop T,
    Room.ordinary_windows W φ m.half hfamily hB hT hR,
    Room.evidence_windows W φ m.half hfamily hB hT (R:=R),
    Room.fold_windows W φ m.half hfamily hB hT (R:=R),
    Room.turn_prices W φ m.half hfamily hB hT (R:=R),
    Room.angle_windows W φ m.half hfamily hB hT hR] with J h₀' hTJ hobs hlift hfold htp hang β₀ hβ₀
  obtain ⟨C₁,α₁,f,hf₁,hf₂,hC₁,hα₁,hk,h₁⟩ := h₀' β₀ hβ₀
  refine ⟨C₁,α₁,hC₁,hα₁,hk,?_⟩
  have hli₀ := hlift f hf₁ C₁ (by linarith only [hC₁])
  have hp₀ := htp f hf₁ C₁ (by linarith only [hC₁])
  have hfo₀ := hfold f hf₁ C₁ (by linarith only [hC₁])
  obtain ⟨n,hf⟩ := eventually_atTop.mp ((origin_at_base W φ m.half B J hb).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (320*R))).and
    (Tangent.Cubic.Feed.wide.and (hobs.and ((Room.reflected_laws W φ m.half B).and
    ((hli₀.and (hfo₀.and (hp₀.and hang))).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))))))))))
  filter_upwards [h₁,scale_tendsto.eventually (eventually_ge_atTop (2*n)),
    scale_tendsto.eventually (first_windows B D₀),scale_tendsto.eventually
      (Trajectory.Body.Link.sufficient D₀ T),scale_tendsto.eventually (eventually_ge_atTop (800:ℝ)),
    scale_tendsto.eventually (eventually_ge_atTop J),hshort,
    scale_tendsto.eventually (probe_switch_rates W φ m.half B C₁ f hfamily.profiles
      (by linarith only [hb]) hf₁ hf₂),
    scale_tendsto.eventually (Tangent.Cubic.Feed.early hp),
    scale_tendsto.eventually (Room.mass_switch_laws W φ m.half B),
    scale_tendsto.eventually (Tangent.Cubic.Feed.early (show 0 < d.s.β/2/4 by positivity))]
    with j h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⟨htl,h₉⟩ he₁ hms he₀ N hl hm g a b e hv
  obtain ⟨he,hx,hs,hwide,ho,hfl,⟨hli,hfo,hp₁,hang₀⟩,hlog⟩ := hf N (by linarith only [hm,h₃])
  have hN := hwide.1
  have hn := zero_le_one.trans hN
  have hy : -(scale j)/100 ≤ -γ*N := by
    linarith only [mul_le_mul_of_nonneg_right hu hn,hl,hn]
  have hbound : -γ*N ≤ -(2*(d.s.β/2))*scale j := by
    linarith only [mul_le_mul_of_nonneg_right hγ hn,mul_le_mul_of_nonneg_left hm s.beta.le]
  have hy' : -γ*N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by linarith only [s.beta,hγ])) hn
  exact (h₂ hl hm g a b e hv).row (hβ:=hb) he hfamily.moving hy hy' hTJ
    e h₅ ht h₄ hN hl hv hd hx (h₈ g).2 hC (h₈ g).1 h₉ hbound h₇ h₆ hwide he₁ hms ho
    he₀ hR hs hfl hd₀ hli hfo hang₀ hlog hp₁ htl hf₁

end Batch
end Critical.Shield.Method.Vary
