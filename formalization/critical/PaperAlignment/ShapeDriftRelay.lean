import PaperAlignment.ShapeDriftOffer
import PaperAlignment.ShapeMovedQuiet
import Critical.TransitArcGreenNear
import PaperAlignment.ShapeJumpTrace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftRelayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeDriftRelaySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftRelayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

def driftOldDifference (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  Reading.jump (d.site hk) z (Move.force d hk (hi.trans hk) X z -
    Move.force d (hi.trans hk) (hi.trans hk) X z) p
omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem driftOld_core (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω)
    (hp : a.b.ref.D = b.b.ref.D) (v : State) (V U P T : Op) (p : PT)
    (hP : P = Shot.sandwich a z v V) (hT : T = Shot.sandwich b z v U) :
    Reading.report a.positive P p =
      ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
        ⟪Shot.returned a b z (Reading.pulse a p.1),
          T (Shot.returned a b z (Reading.pulse a p.2))⟫_ℂ) -
        Reading.jump a z (V-U) p := by
  rw [hP,hT,Reading.report_pulse,Reading.jump,←mul_sub,
    ← Shot.restart a b z hp v V U,←mul_assoc,
    ←Complex.ofReal_mul,div_mul_cancel₀ _ (sq_pos_of_pos a.base_pos).ne']

/-- Restart of the old part of a motion at an arbitrary earlier
boundary, with its kinetic contribution included. -/
theorem driftOld_report (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    Reading.report (d.site hk).positive (Move.current d hk (hi.trans hk) X z) p =
      d.driftOldPulse hk hi X z p - d.driftOldDifference hk hi X z p := by
  let a := d.site hk
  let b := d.site (hi.trans hk)
  let v := ((forward (r₀) w.2.1.2.1) X).2.1
  let V := Move.force d hk (hi.trans hk) X z
  let U := Move.force d (hi.trans hk) (hi.trans hk) X z
  exact driftOld_core a b z (d.same_principal (hi.trans hk) hk) v V U
    (Move.current d hk (hi.trans hk) X z) (Move.current d (hi.trans hk) (hi.trans hk) X z) p
    (Move.current_eq d hk (hi.trans hk) X z) (Move.current_eq d (hi.trans hk) (hi.trans hk) X z)

local instance driftRelayVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

variable {d} in
/-- Pointwise transfer from any earlier safe boundary whose two
returned legs have the prescribed thermal preimages. -/
theorem DriftPanel.driftRelay_bill {hi : i ≤ endIndex}
    (hp : d.DriftPanel hi X) (a : Contact (ℕ → Ω) β) (V : (ℕ → Ω) → Op)
    (heq : a.b.ref.D = (d.site hi).b.ref.D) {θ₁ : ℝ} (ha : a.S ≤ θ₁) {L κ r γ : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hκ : 0 < κ)
    (hγ : 0 ≤ γ) :
    let b := d.site hi
    let T := Move.current d hi hi X
    let D := L*A/b.S^2
    let E := Real.exp (-(γ*A^2))
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (level (F₀.pinned rₛ) N θ i) →
      ∀ (Z : ℝ), b.S*‖T z‖ ≤ (σ₀)*Z →
      ∀ (x : UnitTorus) (p : PT), dist p.1 x ≤ r → dist p.2 x ≤ r →
        (∀ y ∈ ({p.1,p.2} : Set UnitTorus),
          ∃ f, LocalLeg (Shot.warm_pos b.positive) f y r κ D ∧
            ‖Shot.returned a b z (Shot.normalPulse a y)-f‖ ≤ D*E) →
        ‖Reading.report a.positive (Shot.sandwich a z ((forward (r₀) w.2.1.2.1) X).2.1 (V z)) p‖ ≤
          (σ₀)*(pulsePrice θ₁ b.S L A κ * hp.sum x r κ z + pulseLoss θ₁ b.S L A γ * Z) +
          ‖Reading.jump a z (V z - Move.force d hi hi X z) p‖ := by
  intro b T D E
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  filter_upwards [hp.sum_eq] with z hz hs Z hZ x p h₁ h₂ hleg
  obtain ⟨f,hf,huf⟩ := hleg p.1 (by simp)
  obtain ⟨g,hg,hv⟩ := hleg p.2 (by simp)
  have hc := leg_perturb (Shot.warm_pos b.positive) hr hu hκ h₁ h₂ hf hg huf hv he (T z)
  have hs₀ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine (relay_pair a b z heq ((forward (r₀) w.2.1.2.1) X).2.1 (V z)
    (Move.force d hi hi X z) _ (T z) p rfl (Move.current_eq d hi hi X z)).trans (add_le_add ?_ le_rfl)
  have he' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.positive.le ha 3) (sq_nonneg b.base)
  exact (mul_le_mul he' hc (norm_nonneg _) (mul_nonneg
    (pow_nonneg (a.positive.le.trans ha) 3) (sq_nonneg _))).trans (leg_price
    (a.positive.trans_le ha) b.positive hs₀ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (hz hs x r κ) hZ)

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing

def driftShifted {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (z : ℕ → Ω) :=
  Shot.sandwich b.face z ((forward (r₀) w.2.1.2.1) X).2.1
    (totalMotion d (hi.trans hk) X b.cut z)

def driftMarked {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (x : UnitTorus) (ρ a₁ a₂ e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a₁ a₂ 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → d.DeepVacant hk hi z x →
      ∀ p ∈ probeWindow x (256*(Rk)),
        ‖Reading.report b.face.positive (b.driftShifted X z) p‖ ≤
          scaling w A (r₀) X * ‖Y z‖ +
          ‖Reading.jump b.face z (totalMotion d (hi.trans hk) X b.cut z -
            Move.force d (hi.trans hk) (hi.trans hk) X z) p‖

theorem driftRelay {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi) (g : LegRule q)
    (hres : d.DriftReserve)
    (ha : 2 ≤ A) (hf : 4/β^2 ≤ Real.exp A)
    (hl : Alarm.Thermal.Slender (Real.log (rad k))) (hu : 256*(Rk) ≤ 1)
    (h : d.driftProximity (hi.trans hk) X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real ((h₀).safe (ind i))ᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {U : ℝ} (hU : 0 ≤ U) (hv : A^2*(256*(Rk)) ≤ U*(ρ/4)) :
    let t := (256*rad k)^2
    let a := d.site (hi.trans hk)
    let v := (2*(A^2*(256*(Rk))))^4
    let L := Real.exp (g.κ/12)*g.L
    let w := pulsePrice t a.S L A (g.κ/12)
    b.driftMarked X x ρ
      (w*((2*U+5)^4 * (v*((charge₀).D i X / (σ₀)))))
      (w*((2*U+5)^4 * (v*(raw))))
      (w*(v*(ε+4*(raw)*Real.exp (-c))+Real.exp (-(2*(g.κ/12)/3)*A^2)*(raw))+
        pulseLoss t a.S L A g.γ*(raw)) := by
  intro t a v L w₁
  have h₀' := d.fit.pos hk
  have hA := (F₀.pinned rₛ).pos
  have h₂ := a.positive
  have hκ : 0 < g.κ/12 := by have := g.hκ; positivity
  obtain ⟨hp⟩ := d.driftPanel hres (hi.trans hk) X
  obtain ⟨Z,hZ,hz⟩ := d.drift_operator hres (hi.trans hk) X hf
  have hu' : 0 < 256*(Rk) := by positivity
  have hh := d.driftPanel_weighted hp h hρ hr hs he x (sq_pos_of_pos hA) hu' hκ hU hv
  have hw : 0 ≤ w₁ := by unfold w₁ pulsePrice t; positivity
  have hL : 0 ≤ pulseLoss t a.S L A g.γ := by unfold pulseLoss t; positivity
  have hg := hh.pulse (hZ.limit (by decide : 128 ≤ 256)) hw hL
  rw [mul_zero] at hg
  refine ⟨_,hg,?_⟩
  have hface : b.face.S ≤ t := by
    rw [b.face_time]
    exact (((F₀.pinned rₛ).grid.increasing b.recent (d.restart_level_open hk).le).trans (d.restart_front hk).1).trans
      (pow_le_pow_left₀ h₀'.le (le_mul_of_one_le_left h₀'.le (by norm_num : (1:ℝ) ≤ 256)) 2)
  have heq : b.face.b.ref.D = a.b.ref.D := b.face.principal.trans a.principal.symm
  filter_upwards [hp.driftRelay_bill b.face (totalMotion d (hi.trans hk) X b.cut) heq hface
      (L:=L) hu' hu hκ g.hγ.le,hz] with z hq hz' hsafe hslot p hcube
  have h₁ := Metric.mem_ball.mp hcube.1
  have h₂ := Metric.mem_ball.mp hcube.2
  have hsafe' := restart_safer (h₀) (b.old.trans b.recent).le hsafe
  have hmain := hq hsafe' _ hz' x p h₁.le h₂.le (by
    intro y hy'
    apply b.pulse g ha hl hu hslot
    rcases hy' with h|h
    · exact h.symm ▸ h₁.le
    · exact (Set.mem_singleton_iff.mp h).symm ▸ h₂.le)
  refine hmain.trans (add_le_add (mul_le_mul_of_nonneg_left ?_
    (Shot.factor_pos A (r₀) w.2.1.2.1 X).le) le_rfl)
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) hw) le_rfl).trans
    (le_abs_self _)

theorem driftMarked.mono {hk : k ≤ endIndex} {hi : i ≤ k} {b : d.Clearing hk hi}
    {a b₁ e a' b' e' : ℝ} (h : b.driftMarked X x ρ a b₁ e)
    (ha : a ≤ a') (hb : b₁ ≤ b') (he : e ≤ e') : b.driftMarked X x ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩

theorem driftProportional (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (p : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F₀.pinned rₛ) w N θ M) {k i : ℕ} {hk : k ≤ Tangent.Radii.count N A θ}
      {hi : i ≤ k} (b : d.Clearing hk hi) (X : TangentV) {ρ : ℝ},
      d.DriftReserve →
      ((d.site hk).S/(d.site (hi.trans hk)).S ≤ A^p) →
      d.driftProximity (hi.trans hk) X ρ (Real.exp (-40*A)) →
      0 < ρ → ρ/4 ≤ 1 →
      (ν₀).real (d.room.self_of_nhds.safe (level (F₀.pinned rₛ) N θ i))ᶜ ≤
        Real.exp (-256*((historyExponent m+90)*A)) →
      A^2*(256*(A^2*Tangent.Radii.radius N A θ k)) ≤ A^25*(ρ/4) →
      ∀ x : UnitTorus, b.driftMarked X x ρ
        (A^((p+2)*5+123) * ((shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X/scaling w A (Tangent.Radii.radius N A θ 0) X))
        (Real.exp ((historyExponent m+42)*A)) (Real.exp (-38*A)) := by
  obtain ⟨g⟩ := leg_rule q
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1/256 by norm_num))
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((pulse_prices (p+2) (show 0 < g.κ/12 from div_pos g.hκ (by norm_num))
      g.hγ (Real.exp (g.κ/12)*g.L) (historyExponent m)).and hr).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1024:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hN A θ M F₀ rₛ w d k i hk hi b X ρ hres hratio h hρ hρ' hs hv x
  have hA := (F₀.pinned rₛ).pos
  have ha := hn'.trans d.fit.low
  obtain ⟨⟨hc,he⟩,hf⟩ := hT A (hn.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at he
  let R := Tangent.Radii.radius N A θ k
  have hR : 0 < R := d.fit.pos hk
  have hupper := (Real.log_le_iff_le_exp hR).mp (d.radius_upper hk)
  have he' := (mul_le_mul_of_nonneg_left hupper (sq_nonneg A)).trans he
  have hwide : 256*(A^2*R) ≤ 1 := by linarith only [he']
  have hu : 256*R ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hR.le (by nlinarith only [ha] : 1 ≤ A^2))
    (by norm_num : (0:ℝ) ≤ 256)).trans hwide
  have hl : Alarm.Thermal.Slender (Real.log R) := by
    unfold Alarm.Thermal.Slender
    rw [Real.exp_log hR]
    exact ⟨by linarith only [hu,hR],(mul_le_mul_of_nonneg_right
      (by linarith only [Real.pi_le_four] : 2*Real.pi ≤ 256) hR.le).trans hu⟩
  have hr' : (256*R)^2/(d.site (hi.trans hk)).S ≤ A^(p+2) := by
    rw [mul_pow,← d.site_time hk,mul_div_assoc,pow_add,mul_comm (A^p)]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [ha]) _)
      hratio (div_nonneg (d.site hk).positive.le (d.site (hi.trans hk)).positive.le)
      (sq_nonneg A)
  have hz : (256*R)^2 ≤ 1 := by nlinarith only [hu,hR]
  obtain ⟨hp,hu',hv'⟩ := hc rfl hz (d.restart_floor (hi.trans hk) hN) hr'
  rw [show A^2*(A^2*(256*R)) = A^2*(256*(A^2*R)) by ring] at hp hv'
  refine (b.driftRelay g hres (by linarith only [ha]) hf hl hwide h hρ hρ' hs
    (Real.exp_pos _).le x (by positivity) hv).mono ?_ ?_ hv'
  · simp only [←mul_assoc] at hp ⊢
    refine mul_le_mul_of_nonneg_right hp (div_nonneg ?_ (Shot.factor_pos _ _ _ _).le)
    exact ENNReal.toReal_nonneg
  · simp only [←mul_assoc] at hp ⊢
    refine (mul_le_mul_of_nonneg_right (hp.trans hu') (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf

/-- A bound for the whole interval at the raw operator scale. -/
def driftRawAt {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (X : TangentV) (z : ℕ → Ω) (Z : ℝ) : Prop :=
  ‖kinetic ((forward (r₀) w.2.1.2.1) X).2.1‖ ≤ Z ∧
  ‖b.driftShifted X z‖ ≤ Z ∧
  ∀ l ∈ Finset.Icc (ind i) (ind k), ‖totalMotion d (hi.trans hk) X l z‖ ≤ Z

theorem driftRawAt.gap {hk : k ≤ endIndex} {hi : i ≤ k} {b : d.Clearing hk hi}
    {Z : ℝ} (h : b.driftRawAt X z Z)
    {l : ℕ} (hl : l ∈ Finset.Icc (ind i) (ind k)) (he :
      totalMotion d (hi.trans hk) X (ind i) = Move.force d (hi.trans hk) (hi.trans hk) X) :
    ‖totalMotion d (hi.trans hk) X l z - Move.force d (hi.trans hk) (hi.trans hk) X z‖ ≤ 2*Z := by
  rw [← he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.2.2 _ hl)
    (h.2.2 _ (Finset.mem_Icc.mpr ⟨le_rfl,(b.old.trans b.recent).le⟩)))

private theorem driftGross_price {r σ a Y c t : ℝ} (ha : 2 ≤ A) (hs : 0 < σ)
    (hu : 0 ≤ a) (hv : a ≤ Real.exp (8*A)*σ)
    (hy : Y ≤ Real.exp ((r+11)*A))
    (hc : 0 ≤ c) (hc' : c ≤ Real.exp A)
    (ht : Real.exp (-(2*A)) ≤ t) :
    let E := 2*(Real.exp ((r+39)*A)*σ)
    Y*a + E ≤ Real.exp ((r+40)*A)*σ ∧
      c/t * (Y*a + E) ≤ Real.exp ((r+43)*A)*σ := by
  intro E
  have hh : Y*a + E ≤ Real.exp ((r+40)*A)*σ := by
    unfold E
    have hm : Y*a ≤ Real.exp ((r+39)*A)*σ := by
      refine (mul_le_mul hy hv hu (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha])) hs.le
    refine (add_le_add hm le_rfl).trans ?_
    have h₂ : 3 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
    rw [show ∀ x : ℝ, x + 2*x = 3*x from fun x => by ring,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₂
      (Real.exp_pos _).le).trans_eq ?_) hs.le
    rw [←Real.exp_add]; ring_nf
  refine ⟨hh,?_⟩
  have h₁ := (Real.exp_pos _).trans_le ht
  refine ((mul_le_mul_of_nonneg_left hh (div_nonneg hc h₁.le)).trans
    (mul_le_mul_of_nonneg_right (div_le_div₀ (Real.exp_pos _).le hc' (Real.exp_pos _) ht)
      (by positivity))).trans_eq ?_
  rw [←mul_assoc,←Real.exp_sub,←Real.exp_add];ring_nf

theorem driftGross {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hr : d.DriftReserve) (X : TangentV)
    (hf : 4/β^2 ≤ Real.exp A) (hN : 100*Real.log 2 ≤ Real.log N) :
    let E := Real.exp ((historyExponent m+43)*A) * scaling w A (r₀) X
    Capped ν₀ 256 (b.driftShifted X) E ∧
      ∀ j ≤ (F₀.pinned rₛ).grid.k, Capped ν₀ 256 (totalMotion d (hi.trans hk) X j) E := by
  let v := forward (r₀) w.2.1.2.1 X
  let σ := Shot.factor A (r₀) w.2.1.2.1 X
  let hi' := hi.trans hk
  let D := 2*(Real.exp ((historyExponent m+39)*A)*σ)
  intro E
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hu := kineticCost_nn (F₀.pinned rₛ)
  have h₁ : ∀ j ≤ (F₀.pinned rₛ).grid.k, Capped ν₀ 256 (totalMotion d hi' X j) D := by
    exact fun j hj => (hr.full X).supplied (by decide) hi' hj
  have ht : Real.exp (-(2*A)) ≤ b.face.S := by
    rw [b.face_time]
    exact ((d.restart_floor hi' hN).trans (le_mul_of_one_le_left
      (d.site hi').positive.le (by norm_num : (1:ℝ) ≤ 4))).trans b.time
  obtain ⟨hd,hc⟩ := driftGross_price (by linarith only [(F₀.pinned rₛ).large] : 2 ≤ A) hs
    (norm_nonneg v) (velocity_norm (w:=w) (N:=N) (A:=A) (θ:=θ) X) hr.first (by positivity) hf ht
  refine ⟨?_,fun j hj => (h₁ j hj).mono (le_trans
    (le_add_of_nonneg_left (mul_nonneg hu (norm_nonneg _))) (hd.trans ?_))⟩
  · have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
    have htop : b.face.S ≤ 1 := by
      rw [b.face_time]
      exact (((F₀.pinned rₛ).grid.increasing b.recent (d.restart_level_open hk).le).trans
        (d.restart_front hk).1).trans (by
          rw [← d.site_time hk]
          exact under ((d.radius_upper hk).trans (by linarith only [(F₀.pinned rₛ).pos])))
    have hp := b.face.positive
    refine Capped.mono ((h₁ b.cut b.open_cut.le).affine (by decide)
      (mul_nonneg hu (norm_nonneg v)) (by positivity) ?_) hc
    refine .of_forall fun z => ?_
    exact (Reading.sandwich_budget b.face z htop ((h₀).bounded b.open_cut.le (restore W z))
      v.2.1 (totalMotion d hi' X b.cut z)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hv hu) le_rfl) (by positivity))
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(F₀.pinned rₛ).pos])) hs.le
private theorem driftBundle_cost {x q₁ σ A r : ℝ} (ha : 3 ≤ A) (hs : 0 < σ)
    (hx : x ≤ Real.exp (8*A)*σ) (hr : 0 ≤ r) (hq : q₁ ≤ Real.exp A) :
    σ⁻¹*(x+Real.exp ((r+43)*A)*σ+q₁*(Real.exp ((r+43)*A)*σ)) ≤
      Real.exp ((r+45)*A) := by
  let B := Real.exp ((r+43)*A)*σ
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : x ≤ B := hx.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith only [hr,ha])) hs.le)
  rw [inv_mul_le_iff₀ hs]
  refine (add_le_add (add_le_add hh le_rfl) (mul_le_mul_of_nonneg_right hq hB)).trans ?_
  have h₂ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  rw [←two_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₂ hB) le_rfl).trans ?_
  rw [←two_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Real.exp_pos _).le hB)).trans_eq ?_
  unfold B
  rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf

theorem driftBundled {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hr : d.DriftReserve) (X : TangentV)
    (hf : 4/β^2 ≤ Real.exp A) (hN : 100*Real.log 2 ≤ Real.log N)
    (hg : ((F₀.pinned rₛ).grid.k:ℝ) ≤ Real.exp A) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (Real.exp ((historyExponent m+45)*A)) ∧
      ∀ᵐ z ∂ν₀, b.driftRawAt X z (scaling w A (r₀) X * ‖Z z‖) := by
  classical
  let σ := scaling w A (r₀) X
  let v := forward (r₀) w.2.1.2.1 X
  let I := Finset.range (F₀.pinned rₛ).grid.k
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  obtain ⟨⟨Y,hY,hy⟩,hp⟩ := b.driftGross hr X hf hN
  choose! T hT ht using hp
  have hh := Bound.uniform_sum (T:=fun j z => ‖T j z‖) (by decide : (256:ℕ) ≠ 0)
    I (fun j hj => (hT j (Finset.mem_range.mp hj).le).norm)
  have hc : Bound ν₀ 256 (fun _ => ‖v‖) ‖v‖ := Bound.constant (by simp)
  have hb := ((hc.add hY.norm (by decide)).add hh (by decide)).scale σ⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),show I.card = (F₀.pinned rₛ).grid.k from Finset.card_range _] at hb
  refine ⟨_,hb.mono (driftBundle_cost (by linarith only [(F₀.pinned rₛ).large]) hs (velocity_norm
    (w:=w) (N:=N) (A:=A) (θ:=θ) X) (historyExponent_nonneg _) hg),?_⟩
  have ht' : ∀ᵐ z ∂ν₀, ∀ j ∈ I, ‖totalMotion d (hi.trans hk) X j z‖ ≤ T j z :=
    (ae_ball_iff I.countable_toSet).mpr fun j hj => ht j (Finset.mem_range.mp hj).le
  filter_upwards [hy,ht'] with z hz hz'
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have ht₀ := Finset.sum_nonneg (s:=I) fun j _ => norm_nonneg (T j z)
  have hh₀ : ‖v‖ + ‖Y z‖ + (∑ j ∈ I, ‖T j z‖) ≤
      σ * ‖σ⁻¹ • (‖v‖ + ‖Y z‖ + (∑ j ∈ I, ‖T j z‖))‖ := by
    rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
    exact le_abs_self _
  refine ⟨hv.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right ht₀).trans hh₀)),
    (hz.trans (le_abs_self _)).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right ht₀).trans hh₀)),?_⟩
  intro j hj
  have hm : j ∈ I := Finset.mem_range.mpr ((Finset.mem_Icc.mp hj).2.trans_lt
    (d.restart_level_open hk))
  exact ((hz' _ hm).trans (le_abs_self _)).trans ((Finset.single_le_sum
    (f:=fun i => ‖T i z‖) (fun _ _ => norm_nonneg _) hm).trans
    ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hh₀))

end Clearing
end Board
end Gauge
end Critical.Shield.Method.Vary
end
