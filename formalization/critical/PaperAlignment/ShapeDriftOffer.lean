import PaperAlignment.ShapeDriftMeter
import Critical.TransitArcGreenNear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftOfferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeDriftOfferSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftOfferBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

local instance driftOfferVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2
theorem drift_operator (h : d.DriftReserve)
    (hk : k ≤ endIndex) (X : TangentV) (hf : 4/β^2 ≤ Real.exp A) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 256 Y (Real.exp ((historyExponent m+41)*A)) ∧
      ∀ᵐ z ∂ν₀, (d.site hk).S * ‖Move.current d hk hk X z‖ ≤
          scaling w A (r₀) X * ‖Y z‖ := by
  let a := d.site hk
  let σ := scaling w A (r₀) X
  let v := forward (r₀) w.2.1.2.1 X
  have ha := a.positive
  have hb := q.beta
  have hv : ‖v‖ ≤ Real.exp (8*A)*σ := by
    unfold σ scaling Shot.factor
    split
    · rename_i h; unfold v;rw [h,norm_zero];positivity
    rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hh : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [(F₀.pinned rₛ).pos]))

  have he : kineticCost (s₀)*‖v‖ ≤ Real.exp ((historyExponent m+39)*A)*σ := by
    refine (mul_le_mul h.first hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(s₀).pos])) hs.le
  have hg := ((s₀).scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,hy⟩ := d.driftCurrentCap hk hk X
    ((h.full X).2.1 _ hg) ((h.full X).2.2 hk _ hg)
  let L := a.S/σ
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨_,(hY.scale L).mono ?_,?_⟩
  · rw [Real.norm_of_nonneg hl]
    let T := Real.exp ((historyExponent m+39)*A)*σ
    have hu : 0 ≤ T := mul_nonneg (Real.exp_pos _).le hs.le
    have hm : kineticCost (s₀)*‖v‖ + (T+T) ≤ Real.exp A * T := by
      have ha' : 3 ≤ Real.exp A := by linarith only [(s₀).large,Real.add_one_le_exp A]
      change kineticCost (s₀)*‖v‖ ≤ T at he
      linarith only [mul_le_mul_of_nonneg_right ha' hu,he]
    change a.S/σ*((4/β^2/a.S)*(kineticCost (s₀)*‖v‖+(T+T))) ≤ _
    rw [show ∀ x : ℝ, a.S/σ*((4/β^2/a.S)*x) = 4/β^2*x/σ by
      intro x; field_simp; ring,div_le_iff₀ hs]
    refine (mul_le_mul hf hm (by have := kineticCost_nn (s₀); positivity) (Real.exp_pos _).le).trans_eq ?_
    unfold T
    rw [←mul_assoc,←mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf
  filter_upwards [hy] with z hz
  rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg hl]
  have hY' : ‖Move.current d hk hk X z‖ ≤ ‖Y z‖ := hz.trans (le_abs_self _)
  refine (mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ a.S)).trans_eq ?_
  change a.S*‖Y z‖ = σ*(a.S/σ*‖Y z‖)
  field_simp


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem drift_align_norm {σ : ℝ} {a b : ℂ} {e : ℝ}
    (hs : 0 < σ) (h : ‖a-b‖ ≤ σ*e) : ‖‖a‖/σ-‖b‖/σ‖ ≤ e := by
  rw [←sub_div,norm_div,Real.norm_of_nonneg hs.le,div_le_iff₀ hs,Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le a b).trans (h.trans_eq (mul_comm _ _))

set_option Elab.async false in
theorem driftPanel_slots_on {hk : k ≤ endIndex}
    (hp : d.DriftPanel hk X) (h : d.driftProximity hk X ρ ε) (q' : Seed.Cover (ρ/4))
    (hs : (ν₀).real (zone)ᶜ ≤ Real.exp (-256*c)) :
    ∃ u : Slotted W ρ ((charge₀).D k X / (σ₀)) (raw)
      (ε + 4*(raw)*Real.exp (-c)) hp.read,
      ∃ e : Fin q'.n → Fin u.n, ∀ t, u.key t = e (q'.label t.2) := by
  refine ⟨⟨q'.n,q'.center,fun t => q'.label t.2,q'.meas.comp measurable_snd,
    hp.joint,hp.low,hp.high,?_⟩,id,fun _ => rfl⟩
  intro t
  let x := q'.center (q'.label t.2)
  obtain ⟨Z,hZ,hz⟩ := h t x (q'.near _)
  let μ := twins W (Metric.closedBall x ρ)
  have f : MeasurePreserving Prod.fst μ ν₀ := Twin.first _ _
  have g : MeasurePreserving Prod.snd μ ν₀ := Twin.second _ _
  have he := (h₀).safe_meas ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  refine Twin.direct_error f g (hp.high t) hZ he.compl hs ?_
  have eq (z : ℕ → Ω) : d.shapeSample hk X t z =
      Reading.report (d.site hk).positive (Move.current d hk hk X z) t := by
    rfl
  filter_upwards [hz,f.quasiMeasurePreserving.ae hp.actual,g.quasiMeasurePreserving.ae hp.actual]
    with z ha h₁ h₂ hb hc
  have hb' : z.1 ∈ (zone) := not_not.mp hb
  have hc' : z.2 ∈ (zone) := not_not.mp hc
  rw [h₁ t,h₂ t,Set.indicator_of_mem hb',Set.indicator_of_mem hc']
  have ht := ha hb' hc'
  rw [eq,eq] at ht
  exact drift_align_norm (Shot.factor_pos A (r₀) w.2.1.2.1 X) ht

theorem driftPanel_rms {hk : k ≤ endIndex}
    (hp : d.DriftPanel hk X) (h : d.driftProximity hk X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real (zone)ᶜ ≤ Real.exp (-256*c)) {R : ℝ} (hR : 0 ≤ R)
    (π : Measure (PT)) [IsFiniteMeasure π] (x : UnitTorus)
    (hπ : ∀ᵐ t ∂π, dist t.2 x ≤ R*(ρ/4)) :
    Allowance W ρ 128 (fun z => spatialRMS π (fun t => hp.read t z))
      ((2*R+5)^4 * (Real.sqrt (π.real univ)*((charge₀).D k X / (σ₀))))
      ((2*R+5)^4 * (Real.sqrt (π.real univ)*(raw))) 0
      (Real.sqrt (π.real univ)*(ε+4*(raw)*Real.exp (-c))) := by
  obtain ⟨q'⟩ := Seed.cover (show 0 < ρ/4 by positivity)
  obtain ⟨u,e,he⟩ := d.driftPanel_slots_on hp h q' hs
  obtain ⟨J,hJ,hj⟩ := cluster_count q' hρ hr x hR e
  have hh : ∀ᵐ t ∂π, u.key t ∈ J := hπ.mono fun t ht => by rw [he]; exact hj _ ht
  exact (u.rms J hh).mono
    (mul_le_mul_of_nonneg_right hJ (mul_nonneg (Real.sqrt_nonneg _) (hp.low (0,0)).pos))
    (mul_le_mul_of_nonneg_right hJ (mul_nonneg (Real.sqrt_nonneg _) (hp.high (0,0)).pos))
    le_rfl le_rfl


variable {d} in
/-- The measured leg square sum, with both spatial weights at one center. -/
def DriftPanel.sum {hk : k ≤ endIndex} (hp : d.DriftPanel hk X) (x : UnitTorus)
    (r κ : ℝ) (z : ℕ → Ω) :=
  tapered (pairVol) (probeFee x r κ) (fun t => hp.read t z)

/-- The short-radius response needs a polynomial number of local balls.
The cost of projecting onto the balls is controlled by one RMS bound. -/
theorem driftPanel_weighted {hk : k ≤ endIndex}
    (hp : d.DriftPanel hk X) (h : d.driftProximity hk X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real (zone)ᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {R r κ u : ℝ} (hR : 0 < R) (hr' : 0 < r) (hκ : 0 < κ)
    (hu : 0 ≤ u) (hv : R*r ≤ u*(ρ/4)) :
    Allowance W ρ 128 (hp.sum x r κ)
      ((2*u+5)^4 * ((2*(R*r))^4*((charge₀).D k X / (σ₀))))
      ((2*u+5)^4 * ((2*(R*r))^4*(raw))) 0
      ((2*(R*r))^4*(ε+4*(raw)*Real.exp (-c))+Real.exp (-(2*κ/3)*R)*(raw)) := by
  let S := probeWindow x (R*r)
  have ht : MeasurableSet S := probeWindow_meas x
  have hh : ∀ᵐ t ∂(pairVol).restrict S, dist t.2 x ≤ u*(ρ/4) := by
    exact (ae_restrict_mem ht).mono (fun t h => (Metric.mem_ball.mp h.2).le.trans hv)
  have hb := d.driftPanel_rms hp h hρ hr hs hu ((pairVol).restrict S) x hh
  have hz := hb.tapered ht (probeFee_upper x hr' hκ)
    (Real.exp_pos (-(2*κ/3)*R)).le (probeFee_tail x hr' hκ)
    hp.joint (hp.high (0,0)).pos (fun t => (hp.high t).limit (by decide : 128 ≤ 256))
  have hm := probeWindow_mass x (mul_pos hR hr')
  have hs₀ : Real.sqrt ((pairVol).real univ) = 1 := by simp
  rw [hs₀,one_mul] at hz
  refine hz.mono ?_ ?_ le_rfl ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hp.low (0,0)).pos)
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hp.high (0,0)).pos)
      (by positivity)
  · exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) le_rfl


variable {d} in
theorem DriftPanel.sum_eq {hk : k ≤ endIndex} (hp : d.DriftPanel hk X) :
    ∀ᵐ z ∂ν₀, z ∈ (zone) → ∀ (x : UnitTorus) (r κ : ℝ),
      hp.sum x r κ z = ((d.site hk).S^3/(σ₀)) *
        Real.sqrt (Shot.Thermal.energy (Shot.warm_pos (d.site hk).positive)
          (Move.current d hk hk X z) (taperLeg x r κ) (taperLeg x r κ)) := by
  filter_upwards [hp.actual] with z hz h x r κ
  unfold DriftPanel.sum
  simp_rw [hz,Set.indicator_of_mem h]
  exact report_tapered (d.site hk).positive _ x r κ (Shot.factor_pos A (r₀) w.2.1.2.1 X)

def driftOldPulse (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :=
  let a := d.site hk
  let b := d.site (hi.trans hk)
  let input (x : UnitTorus) := Shot.returned a b z (Reading.pulse a x)
  ((a.S^3 / a.base^2:ℝ):ℂ) * (((b.base^2:ℝ):ℂ) *
    ⟪input p.1,Move.current d (hi.trans hk) (hi.trans hk) X z (input p.2)⟫_ℂ)

private theorem drift_normal_return (a b : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) :
    Shot.returned a b z (Shot.normalPulse a x) = ((a.base⁻¹:ℝ):ℂ) •
      Shot.returned a b z (Reading.pulse a x) := by
  unfold Shot.returned Shot.normalPulse Reading.pulse
  rw [map_smul,map_smul,smul_sub]

theorem driftOld_pulse_norm (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    let a := d.site hk
    let b := d.site (hi.trans hk)
    let input (x : UnitTorus) := Shot.returned a b z (Shot.normalPulse a x)
    ‖d.driftOldPulse hk hi X z p‖ =
      a.S^3*b.base^2*‖⟪input p.1,Move.current d (hi.trans hk) (hi.trans hk) X z (input p.2)⟫_ℂ‖ := by
  let a := d.site hk
  let b := d.site (hi.trans hk)
  have ha := a.positive
  have hb := a.base_pos
  dsimp only [driftOldPulse]
  rw [drift_normal_return,drift_normal_return,map_smul,inner_smul_left,inner_smul_right,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_mul,norm_mul,
    Complex.conj_ofReal,Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ (d.site hk).S^3 / (d.site hk).base^2 by exact div_nonneg (pow_nonneg ha.le _) (sq_nonneg _)),
    Real.norm_of_nonneg (show 0 ≤ (d.site hk).base⁻¹ from inv_nonneg.mpr hb.le)]
  rw [div_eq_mul_inv,←inv_pow]
  ring

variable {d} in
/-- Pointwise transfer from any earlier safe boundary whose two
returned legs have the prescribed thermal preimages. -/
theorem DriftPanel.pulse_bill {hk : k ≤ endIndex} {hi : i ≤ k}
    (hp : d.DriftPanel (hi.trans hk) X) {L κ r γ : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hκ : 0 < κ)
    (hγ : 0 ≤ γ) :
    let a := d.site hk
    let b := d.site (hi.trans hk)
    let T := Move.current d (hi.trans hk) (hi.trans hk) X
    let D := L*A/b.S^2
    let E := Real.exp (-(γ*A^2))
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (level (F₀.pinned rₛ) N θ i) →
      ∀ (Z : ℝ), b.S*‖T z‖ ≤ (σ₀)*Z →
      ∀ (x : UnitTorus) (p : PT), dist p.1 x ≤ r → dist p.2 x ≤ r →
        (∀ y ∈ ({p.1,p.2} : Set UnitTorus),
          ∃ f, LocalLeg (Shot.warm_pos b.positive) f y r κ D ∧
            ‖Shot.returned a b z (Shot.normalPulse a y)-f‖ ≤ D*E) →
        ‖d.driftOldPulse hk hi X z p‖ ≤ (σ₀)*
          (pulsePrice a.S b.S L A κ * hp.sum x r κ z + pulseLoss a.S b.S L A γ * Z) := by
  intro a b T D E
  have he : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  filter_upwards [hp.sum_eq] with z hz hs Z hZ x p h₁ h₂ hleg
  obtain ⟨f,hf,huf⟩ := hleg p.1 (by simp)
  obtain ⟨g,hg,hv⟩ := hleg p.2 (by simp)
  have hc := leg_perturb (Shot.warm_pos b.positive) hr hu hκ h₁ h₂ hf hg huf hv he (T z)
  have hs₀ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [d.driftOld_pulse_norm hk hi X z p]
  exact (mul_le_mul_of_nonneg_left hc (mul_nonneg (pow_nonneg a.positive.le 3)
    (sq_nonneg _))).trans (leg_price a.positive b.positive hs₀ (Shot.Tariff.right b)
      (Real.sqrt_nonneg _) (norm_nonneg _) (Real.exp_pos _).le (hz hs x r κ) hZ)

def DriftPointOffer (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (x : UnitTorus)
    (ρ a b e : ℝ) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a b 0 e ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (level (F₀.pinned rₛ) N θ i) → d.VacantSlot hk hi z x →
      ∀ p : PT, dist p.1 x ≤ A^2*rad k → p.2 = x → ‖d.driftOldPulse hk hi X z p‖ ≤
        scaling w A (r₀) X * ‖Y z‖

theorem driftPoint_offer (g : LegRule q) (hk : k ≤ endIndex) (hi : i ≤ k)
    (ht : level (F₀.pinned rₛ) N θ i ≤ level (F₀.pinned rₛ) N θ k) (hres : d.DriftReserve)
    (ha : 2 ≤ A) (hf : 4/β^2 ≤ Real.exp A)
    (hl : Alarm.Thermal.Slender (Real.log (rad k))) (hu : A^2*rad k ≤ 1)
    (hb : 4*(d.site (hi.trans hk)).S ≤ (d.site hk).S)
    (h : d.driftProximity (hi.trans hk) X ρ ε) (hρ : 0 < ρ) (hr : ρ/4 ≤ 1)
    (hs : (ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ i))ᶜ ≤ Real.exp (-256*c)) (he : 0 ≤ ε)
    (x : UnitTorus) {U : ℝ} (hU : 0 ≤ U) (hv : A^2*(A^2*rad k) ≤ U*(ρ/4)) :
    let a := d.site hk
    let b := d.site (hi.trans hk)
    let v := (2*(A^2*(A^2*rad k)))^4
    let w := pulsePrice a.S b.S g.L A g.κ
    d.DriftPointOffer hk hi X x ρ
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
    with z he hz' hsafe hslot p hx hx'
  have hy : dist p.2 x ≤ A^2*rad k := by rw [hx',dist_self];exact hu'.le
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
theorem DriftPointOffer.mono {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus}
    {a b e a' b' e' : ℝ} (h : d.DriftPointOffer hk hi X x ρ a b e)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') : d.DriftPointOffer hk hi X x ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩


theorem driftPoint_offer_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
      ∀ x : UnitTorus, d.DriftPointOffer hk hi X x ρ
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
  obtain ⟨hl,hu,_⟩ := d.restart_cube hk ha (hM.trans d.fit.low) he
  have ha' : (d.site hk).S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [hA]))
  have hi' := d.restart_floor (hi.trans hk) hN
  obtain ⟨hp,hu',hv'⟩ := hc (d.site_time hk) ha' hi' hratio
  refine (d.driftPoint_offer g hk hi ht hres (by linarith only [ha]) hf hl hu hb h hρ hρ'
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
