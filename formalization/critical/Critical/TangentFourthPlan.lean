import Critical.TangentFourthRoom
import Critical.TangentStartTape
import Critical.OriginJetWaveCost
import Critical.TangentFourthPay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fourthPlanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Outer Charge

open Shot

open Shield.Alarm.OffBall.Collar

theorem fourth_mass (hw : w ∈ Plate β J A) {r : ℝ} (hr : h.data.i.ε^2 ≤ r) :
    |h.data.c-1| ≤ 2*|J| *amplitudeSq h.data.i r h.data.g/r := by
  have he := h.data.i.positive
  have hs : 0 < r := (sq_pos_of_pos he).trans_le hr
  have hd : |h.data.c-1| ≤ 2*|J| *h.data.g^2/h.data.i.ε^2 := by
    rw [data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hw.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have hc : 1 ≤ r/h.data.i.ε^2 := (one_le_div (by positivity)).mpr hr
  exact hd.trans ((le_mul_of_one_le_right (by positivity) hc).trans_eq (by
    unfold amplitudeSq
    field_simp
    ring))

theorem fourth_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    let a := h.contact hj.le hy
    a.S = Tangent.Radii.radius N A θ 0 ^ 2 → ∀ E,
    Nonempty (Outer.Block.Motion φ (Seed.copy W 0) h.data.i a E
      h.data.g h.data.c (Real.sqrt a.S) (root N)) := by
  obtain ⟨D,hD,hd⟩ := Outer.Block.free_brackets (Ω := ℕ → Ω) (δ := β)
  obtain ⟨F,hF,hf⟩ := Outer.Block.resolved_brackets (Ω := ℕ → Ω) q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let Y := D*Real.sqrt (energyPrice φ)
  let Z := Outer.Block.liftFactor φ Y F (2*|J|)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hZ : 0 ≤ Z := by unfold Z Outer.Block.liftFactor; positivity
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp
    ((block_charges W φ m B D hD hb).and (small_sections q.setup.beta))
  filter_upwards [eventually_ge_atTop N₀,grows.eventually (eventually_ge_atTop F),
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    grows.eventually (eventually_ge_atTop (Z+Y))] with N hN h₁ hx hx' hJ hp hv
  intro A θ s w h hw p j hj y hy ha a he E
  obtain ⟨hl,hu,hp',hu',hg,-⟩ := h.plate_physical hw p hx hx' hJ hp he
  obtain ⟨hq,hq',-⟩ := h.plate_strength hw p
  obtain ⟨h₂,h₃⟩ := h₀ A (hN.trans p.low)
  obtain ⟨h₄,h₅⟩ := h₃ a.S (s.grid.onArc hj.le hy).short
  have ht := a.positive
  have hσ := Real.sqrt_pos.mpr ht
  have hs := (Real.sq_sqrt ht.le).symm
  have hc := hd hσ h₄ h₅ h.cube a rfl hs
  rw [← hs] at hc
  have hG (z) : Outer.Block.Oscillates (Real.sqrt a.S) (F*a.S) (a.G z) := by
    have hh := hf hσ h₄ h₅ h.cube a rfl hs z (h.prior_prepared hj.le hy hσ hs z)
    rwa [← hs] at hh
  have h₂' : Scale (root N) 1 (Z+Y) := Scale.fixed hg.big (by positivity) hv
  refine ⟨Y,F,F*prefactor s a.S,2*|J|,hσ,hs,by linarith only [hx],
    by rw [← hs];exact hu',hg,h.data.g_positive,h₂'.shrink hY (le_add_of_nonneg_left hZ),hF,by positivity,h₂',
    h₂ h hw.1 hq hq' hj.le hy ha hl hu hc E,?_,(Scale.fixed hg.big hF h₁).mul hp',
    h.fourth_mass hw hl,Outer.Block.Steady.of_ae (.of_forall hG) (by positivity)⟩
  intro z
  have hr := (hG z).bound [] (by decide)
  simp only [Outer.Block.bracketList,List.length_nil,pow_zero,TwoLoop.Return.Difference.Fourth.tariff,
    mul_one] at hr
  have hz : ‖a.bare z‖ ≤ prefactor s a.S / a.S :=
    (h.bare_smooth hj hy 0 (by simp [squareSum,periodicFrequency]) z).zero
  refine (norm_mul_le _ _).trans ((mul_le_mul hr hz (norm_nonneg _) ((norm_nonneg _).trans hr)).trans_eq ?_)
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary

