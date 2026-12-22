import Critical.MeterFourthSpread
import Critical.MeterScanField

/-! A common centred fourth-moment bound for all actual observations,
before selecting the neighbouring schedules at an integer. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalOnStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open Alarm.Mass.Force

def FourthAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) : Prop :=
  ∀ {A M L : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
    N ≤ A → A ≤ M → ⌊M⌋₊ = ⌊A⌋₊ → M ≤ L → L ≤ 2*N →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
    FourthBound (supply P) (Alarm.Kernel.constant (g.scanField M x (-N/100))) C

theorem fourth_on_strip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) (rates : Contact.Rates) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ {R : ℝ} {a : Trajectory.Rules},
      Gain W φ m B J R (rates.height φ β J) N a → FourthAt W φ m B J R N C := by
  obtain ⟨A,H,γ,N₀,hH,hγ,hh⟩ := spreads W φ m (2+1) B d.profiles
  have hp := pace_pos hγ
  obtain ⟨T,ht⟩ := spatial_cost (show 0 < pace γ/64/16 by positivity)
  refine ⟨tally A H γ 4*(1+T)^7+3*(tally A H γ 2*(1+T)^7)^2,?_⟩
  filter_upwards [Mesh.log_clearance,eventually_ge_atTop (1024:ℝ),eventually_ge_atTop N₀]
    with N hlog hn hn'
  intro R a hg A' M L g v x hA hl hf hL hu hx hs
  have hM := hA.trans hl
  have hm := hL.trans hu
  have hi := hg.inward v hM hx
  obtain ⟨w,r,he,hy,_,hr,_⟩ := timed_visit hb hβ hn hM hm hL
    (by linarith only [hu,hM]) le_rfl (by linarith only [hn])
    (hlog hM hm (by linarith only [hn])) hx hi hs
  have hv := time_record hx hi hs he hy
  obtain ⟨j,hj,hj'⟩ := v.time_face hb hβ hM hm x
  obtain ⟨h₁,h₂,h₃⟩ := g.scan_agree (v:=v) hl hf hj hj'
  obtain ⟨h₄,h₅,_⟩ := observed_on_arc r he hv h₁ h₂ (by linarith only [hr,hn])
  have heq : w.p.i.length = M := by rw [he,v.at_length]
  have ho := hv.1.origin
  have hsp := hh ho (hn'.trans (hM.trans_eq heq.symm)) r _ h₄ _ h₅
  have hx' := retained_field ho r h₄ h₅
  rw [he] at hx'
  rw [h₃,hx']
  exact (r.inputs ho h₄ h₅).fourth_bound hp (tally_nonneg hH _ _ _) (tally_nonneg hH _ _ _)
    (by linarith only [hn]) ht (hsp 2 (by decide)) (hsp 4 le_rfl)

end Gauge
end Critical.Shield.Method.Vary
