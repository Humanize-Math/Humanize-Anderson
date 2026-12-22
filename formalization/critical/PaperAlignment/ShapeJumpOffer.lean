import PaperAlignment.ShapeDriftOffer
import Critical.SpatialRestartWindows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpOfferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpOfferSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpOfferBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "Z₀" => (ℕ → Ω)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal Shot Cubic.Warm
open scoped ComplexConjugate
variable {t : ℝ} {e r : ℕ}

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "s₀" => (F₀.pinned rₛ)
local notation "zone" => Room.safe (h₀) (ind k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)

local instance shapeJumpOfferVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2
omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem cube_inside (ha : 2 ≤ A) (hl : M*Real.log N + 1 ≤ A^2) {r : ℝ}
    (hr : 0 < r) {x : UnitTorus} {p : PT} (hp : p ∈ Shot.cube r (M*Real.log N) x) :
    dist p.1 x ≤ A^2*r ∧ dist p.2 x ≤ A^2*r := by
  have hh : 1 ≤ A^2 := by nlinarith
  obtain ⟨h₁,h₂⟩ := hp
  refine ⟨by linarith only [h₁,hr,mul_le_mul_of_nonneg_right hh hr.le],?_⟩
  refine (dist_triangle p.2 p.1 x).trans ?_
  rw [dist_comm p.2]
  linarith only [h₁,h₂,hr,mul_le_mul_of_nonneg_right hl hr.le]

def ShapeBoxOffer (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (x : UnitTorus)
    (ρ a b e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a b 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (level (F₀.pinned rₛ) N θ i) → d.VacantSlot hk hi z x →
      ∀ p ∈ Shot.cube (rad k) (M*Real.log N) x, ‖d.driftOldPulse hk hi X z p‖ ≤
        scaling w A (r₀) X * ‖Y z‖

theorem shapeBoxOffer (g : LegRule q) (hk : k ≤ endIndex) (hi : i ≤ k)
    (ht : level (F₀.pinned rₛ) N θ i ≤ level (F₀.pinned rₛ) N θ k) (hres : d.DriftReserve)
    (ha : 2 ≤ A) (hf : 4/β^2 ≤ Real.exp A)
    (hl : Alarm.Thermal.Slender (Real.log (rad k))) (hu : A^2*rad k ≤ 1)
    (hb : 4*(d.site (hi.trans hk)).S ≤ (d.site hk).S) (hM : M*Real.log N + 1 ≤ A^2)
    (h : d.driftProximity (hi.trans hk) X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ i))ᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {U : ℝ} (hU : 0 ≤ U) (hv : A^2*(A^2*rad k) ≤ U*(ρ/4)) :
    let a := d.site hk
    let b := d.site (hi.trans hk)
    let v := (2*(A^2*(A^2*rad k)))^4
    let w := pulsePrice a.S b.S g.L A g.κ
    d.ShapeBoxOffer hk hi X x ρ
      (w*((2*U+5)^4 * (v*((charge₀).D i X / (σ₀)))))
      (w*((2*U+5)^4 * (v*(raw))))
      (w*(v*(ε+4*(raw)*Real.exp (-c))+Real.exp (-(2*g.κ/3)*A^2)*(raw))+
        pulseLoss a.S b.S g.L A g.γ*(raw)) := by
  intro a b v₁ w₁
  have h₀' := d.fit.pos hk
  have hA := (F₀.pinned rₛ).pos
  have h₁ := a.positive
  have h₂ := b.positive
  obtain ⟨hp⟩ := d.driftPanel hres (hi.trans hk) X
  obtain ⟨Z,hZ,hz⟩ := d.drift_operator hres (hi.trans hk) X hf
  have hu' : 0 < A^2*rad k := by positivity
  have hh := d.driftPanel_weighted hp h hρ hr hs he x (sq_pos_of_pos hA) hu' g.hκ hU hv
  have hw : 0 ≤ w₁ := by unfold w₁ pulsePrice; positivity
  have hL : 0 ≤ pulseLoss a.S b.S g.L A g.γ := by unfold pulseLoss; positivity
  have hg := hh.pulse (hZ.limit (by decide : 128 ≤ 256)) hw hL
  rw [mul_zero] at hg
  refine ⟨_,hg,?_⟩
  filter_upwards [hp.pulse_bill (hk:=hk) (hi:=hi) (L:=g.L) hu' hu g.hκ g.hγ.le,hz]
    with z he hz' hsafe hslot p hcube
  obtain ⟨hx,hy⟩ := cube_inside ha hM h₀' hcube
  have hu' := he hsafe _ hz' x p hx hy (by
    intro y hy'
    apply d.slot_pulse g hk hi ht ha hl hu hb hslot
    rcases hy' with h|h
    · exact h.symm ▸ hx
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hy)
  refine hu'.trans (mul_le_mul_of_nonneg_left ?_ (Shot.factor_pos A (r₀) w.2.1.2.1 X).le)
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) hw) le_rfl).trans
    (le_abs_self _)

variable {d} in
theorem ShapeBoxOffer.mono {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus}
    {a b e a' b' e' : ℝ} (h : d.ShapeBoxOffer hk hi X x ρ a b e)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') : d.ShapeBoxOffer hk hi X x ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩


theorem shapeBoxOfferUniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F₀.pinned rₛ) w N θ M) {k i : ℕ} (hk : k ≤ Tangent.Radii.count N A θ)
      (hi : i ≤ k) (X : TangentV) {ρ : ℝ},
      level (F₀.pinned rₛ) N θ i ≤ level (F₀.pinned rₛ) N θ k → d.DriftReserve →
      4*(d.site (hi.trans hk)).S ≤ (d.site hk).S →
      (d.site hk).S/(d.site (hi.trans hk)).S ≤ A^n →
      d.driftProximity (hi.trans hk) X ρ (Real.exp (-40*A)) →
      0 < ρ → ρ/4 ≤ 1 →
      (ν₀).real (d.room.self_of_nhds.safe (level (F₀.pinned rₛ) N θ i))ᶜ ≤
        Real.exp (-256*((historyExponent m+90)*A)) →
      A^2*(A^2*(Tangent.Radii.radius N A θ k)) ≤ A^25*(ρ/4) →
      ∀ x : UnitTorus, d.ShapeBoxOffer hk hi X x ρ
        (A^(n*5+123) * ((shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X/scaling w A (Tangent.Radii.radius N A θ 0) X))
        (Real.exp ((historyExponent m+42)*A)) (Real.exp (-38*A)) := by
  obtain ⟨g⟩ := leg_rule q
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((pulse_prices n g.hκ g.hγ g.L (historyExponent m)).and hr).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (7:ℝ),eventually_ge_atTop (M+1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hM hN A θ F₀ rₛ w d k i hk hi X ρ ht hres hb hratio h hρ hρ' hs hv x
  have hA := (F₀.pinned rₛ).pos
  have ha := hn'.trans d.fit.low
  obtain ⟨⟨hc,he⟩,hf⟩ := hT A (hn.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at he
  obtain ⟨hl,hu,hlen⟩ := d.restart_cube hk ha (hM.trans d.fit.low) he
  have ha' : (d.site hk).S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [hA]))
  have hi' := d.restart_floor (hi.trans hk) hN
  obtain ⟨hp,hu',hv'⟩ := hc (d.site_time hk) ha' hi' hratio
  refine (d.shapeBoxOffer g hk hi ht hres (by linarith only [ha]) hf hl hu hb hlen h hρ hρ'
    hs (Real.exp_pos _).le x (by positivity) hv).mono ?_ ?_ hv'
  · simp only [←mul_assoc] at hp ⊢
    refine mul_le_mul_of_nonneg_right hp (div_nonneg ?_ (Shot.factor_pos _ _ _ _).le)
    exact ENNReal.toReal_nonneg
  · simp only [←mul_assoc] at hp ⊢
    refine (mul_le_mul_of_nonneg_right (hp.trans hu') (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf



end Board
end Gauge
end Critical.Shield.Method.Vary
end
