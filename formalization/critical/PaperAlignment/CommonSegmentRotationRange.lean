import PaperAlignment.CommonSegmentRotation
import Critical.SpatialRestartOrbitAdaptiveBounds
import FixedMass.Talenti

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentRotationRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}


theorem rotation_ranges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Family m)
    (hb : β ≤ 1/100000000) (hB : 0 < B) (hR : 0 ≤ R) (hd : δ < 1/200) (hd₀ : 0 ≤ δ) :
    ∀ᶠ J in atTop, ∀ {C f C₁ K₀ A₀ : ℝ}, 0 < f → f ≤ β/32 → 2 ≤ C₁ → 1 ≤ K₀ → 0 ≤ A₀ →
    ∃ H P₀ V₀ : ℝ, ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M →
      RotationRange W φ m B J R N M δ C f C₁ K₀ A₀ H P₀ V₀ := by
  have hp := q.beta
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨P₀,hP⟩ := Meter.leading_bounds.exists
  obtain ⟨H,hH',hPH⟩ := (Meter.leading_bounds.and (eventually_ge_atTop (2*P₀/β))).exists
  have hPH' : 2*P₀ ≤ β*H := by rw [mul_comm _ H]; exact (div_le_iff₀ hp).mp hPH
  let V₀ := max H 102401
  filter_upwards [Room.ordinary_windows W φ m family hB hT hR,
    Room.evidence_windows W φ m family hB hT (R:=R),
    Room.fold_windows W φ m family hB hT (R:=R),
    Room.turn_prices W φ m family hB hT (R:=R),
    Room.angle_windows W φ m family hB hT hR,
    eventually_gt_atTop (800:ℝ)] with J hobs hlift hfold htp hang hJ C f C₁ K₀ A₀ hf₁ hf₂ hC₁ hK₀ hA₀
  refine ⟨H,P₀,V₀,?_⟩
  have hli₀ := hlift f hf₁ C₁ (by linarith only [hC₁])
  have hp₀ := htp f hf₁ C₁ (by linarith only [hC₁])
  have hfo₀ := hfold f hf₁ C₁ (by linarith only [hC₁])
  obtain ⟨n,hf⟩ := eventually_atTop.mp ((origin_at_base W φ m B J hb).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))).and
    ((Tangent.Origin.grows.eventually (eventually_ge_atTop (320*R))).and
    (Tangent.Cubic.Feed.wide.and (hobs.and ((Room.reflected_laws W φ m B).and
    ((hli₀.and (hfo₀.and (hp₀.and hang))).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))))))))))
  obtain ⟨n₃,hrotate⟩ := eventually_atTop.mp
    ((Tangent.Cubic.Feed.Scalar.RotatingSize.eventually H hK₀ hA₀).and
      ((Tangent.Origin.grows.eventually (eventually_ge_atTop (8*V₀^6))).and
      ((Tangent.Origin.grows.eventually (eventually_ge_atTop (6*H))).and
        (scalar_at_base W φ m family.profiles B J hb))))
  obtain ⟨M₀,hm₀⟩ := eventually_atTop.mp
    ((Batch.probe_switch_rates W φ m B C₁ f family.profiles
      (by linarith only [hb]) hf₁ hf₂).and ((Tangent.Cubic.Feed.early hp).and
        ((Room.mass_switch_laws W φ m B).and
          (Tangent.Cubic.Feed.early (show 0 < β/4 by positivity)))))
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop n₃,eventually_ge_atTop (2*C/β),
    eventually_ge_atTop M₀,eventually_ge_atTop J,
    Tangent.Origin.grows.eventually (eventually_ge_atTop (max 1 H))]
    with N hn hn₃ hex hM₀ hj hmax M hl
  obtain ⟨he,hx,hs,hwide,ho,hfl,⟨hli,hfo,hp₁,hang₀⟩,hlog⟩ := hf N hn
  obtain ⟨hsz,hpw,hn₆,hbase⟩ := hrotate N hn₃
  obtain ⟨⟨htl,h₉⟩,he₁,hms,he₀⟩ := hm₀ M (hM₀.trans hl)
  obtain ⟨hroot,h₁₂⟩ := max_le_iff.mp hmax
  have hprice : C ≤ Real.exp (β/2*M) := by
    linarith only [(div_le_iff₀ hp).mp (hex.trans hl),Real.add_one_le_exp (β/2*M)]
  exact ⟨hb,he,family.moving,hwide.1,hd,hx,hprice,h₉,hj.trans hl,hJ.le.trans (hj.trans hl),
    hwide,he₁,hms,ho,he₀,hR,hs,hfl,hd₀,hli,hfo,hang₀,hlog,hp₁,htl,hf₁,hP,hH',hPH',
    hn₆.trans (le_self_pow₀ hroot (by decide : (2:ℕ) ≠ 0)),le_max_left _ _,le_max_right _ _,
    hpw,hbase,hsz,h₁₂.trans (le_self_pow₀ hroot (by decide : (75:ℕ) ≠ 0)),hJ⟩

#print axioms rotation_ranges
end Gauge
end Critical.Shield.Method.Vary
