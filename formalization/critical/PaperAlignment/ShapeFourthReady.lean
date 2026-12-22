import PaperAlignment.ShapeReadControl
import Critical.TangentFourthSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segfourthPlanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem segment_block_charges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (D : ℝ) (hD' : 0 ≤ D) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    let a := h.contact hj hy
    let T := amplitudeSq h.data.i a.S h.data.g
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    Outer.Block.Oscillates (Real.sqrt a.S) (D*a.S) (a.a.shortGreen a.s) →
    ∀ E, Outer.Block.Charges (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i a E h.data.g h.data.c
      (Real.sqrt a.S) (D*Real.sqrt (energyPrice (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩))) T := by
  let C := 1+8*(4*(D*Real.sqrt (energyPrice (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩))))
  let H₀ := historyFactor q (2+1) B
  filter_upwards [eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),
    clip_rate (C^2) (Density.clipPrice B (segmentD φ ψ)),
    history_rate ((C*8000000)^2) H₀ q.setup.loss.K hb (sq_nonneg _)]
      with A hn hc' hh'
  intro tₛ htₛ s w h hA hg hq j hj y hy ha a T hu hx hd E
  let V := Seed.copy W 0
  have hi := point_clear (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (hn.trans hA) h.data
  have hi' : h.data.i.ε * (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ).radius < 1 / 2 := by linarith only [hi,h.data.i.positive]
  have hl : 1 ≤ a.S^2/h.data.i.ε^4 := by
    have hh := (one_le_div (sq_pos_of_pos h.data.i.positive)).mpr hu
    exact (one_le_pow₀ (n := 2) hh).trans_eq (by ring)
  have he : T = h.data.g^2*(a.S^2/h.data.i.ε^4) := by unfold T amplitudeSq; ring
  obtain ⟨ha',hclip⟩ := hc' (sq_pos_of_pos h.data.g_positive) hq hl hx
  have han : T ≤ 1 := he.trans_le ha'
  have hhist := hh' hg hl (Nat.cast_nonneg j) ((Nat.cast_le.mpr hj).trans s.grid.count)
    (show 0 ≤ layerFee s a.S b by unfold layerFee; positivity)
    (h.fee_limit hA a.positive b)
  rw [← he] at hclip hhist
  have hD := segment_probe φ ψ htₛ h.data.i hi
  have hdc : Density.Small (Seed.product P) (Density.clipWeight (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i B a.S)
      (Density.clipPrice B (segmentD φ ψ)*T^6) := Density.clip_small (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i (s.start 0).hb hu hD
  have hsp : Sparse (Seed.product P) (Density.clipOperator (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i B a.S)
      (Real.sqrt (Density.clipPrice B (segmentD φ ψ)*T^6)) :=
    ⟨Real.sqrt_nonneg _,_,_,hdc,Density.clip_bounds (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i B a.S,
      (Real.sq_sqrt hdc.positive).symm.le⟩
  have hm := q.setup.bound
  have hh := s.startTime_pos
  have hl' (l) (hl : l < j) :=
    m.increase_brackets W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l (hl.trans_le hj) (Real.exp_pos _).le a.positive
      (by positivity : 0 ≤ 2*(q.setup.potential/s.startTime))
      ((s.grid.increasing hl hj).trans (s.grid.onArc hj hy).before)
      (ha l hl) (h.layer_bound l (hl.trans_le hj))
  refine Outer.Block.charges (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) V h.data.i a
    (Y := fun l z => (a.S:ℂ) • h.layerDelta l z) h.cube rfl hi' (Real.sqrt_nonneg _)
    hD' hd rfl rfl han (Outer.Block.Scattered.commuting (Real.sqrt_nonneg _) ?_ hsp) hl'
    (h.layer_split hj hy) ?_
  · intro z d
    rw [Density.clipOperator,bracket_scale,shift_commutes,smul_zero]
  · exact trial_price (by positivity) hdc.positive
      (show 0 ≤ layerFee s a.S b by unfold layerFee; positivity)
      (Nat.cast_nonneg _) han hclip hhist

theorem segment_fourth_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {A θ : ℝ} {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    let a := h.contact hj.le hy
    a.S = Tangent.Radii.radius N A θ 0 ^ 2 → ∀ E,
    Nonempty (Outer.Block.Motion (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i a E
      h.data.g h.data.c (Real.sqrt a.S) (root N)) := by
  obtain ⟨D,hD,hd⟩ := Outer.Block.free_brackets (Ω := ℕ → Ω) (δ := β)
  obtain ⟨F,hF,hf⟩ := Outer.Block.resolved_brackets (Ω := ℕ → Ω) q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let Y := D*Real.sqrt (energyPrice (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩))
  let Z := Outer.Block.liftFactor (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) Y F (2*|J|)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hZ : 0 ≤ Z := by unfold Z Outer.Block.liftFactor; positivity
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp
    ((segment_block_charges W φ ψ m B D hD hb).and (small_sections q.setup.beta))
  filter_upwards [eventually_ge_atTop N₀,grows.eventually (eventually_ge_atTop F),
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    grows.eventually (eventually_ge_atTop (Z+Y))] with N hN h₁ hx hx' hJ hp hv
  intro tₛ htₛ A θ s w h hw p j hj y hy ha a he E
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
    h₂ htₛ h hw.1 hq hq' hj.le hy ha hl hu hc E,?_,(Scale.fixed hg.big hF h₁).mul hp',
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
