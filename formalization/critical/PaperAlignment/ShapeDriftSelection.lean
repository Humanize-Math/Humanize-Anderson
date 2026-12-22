import PaperAlignment.ShapeDriftWatch
import PaperAlignment.ShapeDriftReady
import PaperAlignment.ShapeDriftPulse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftSelectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeDriftSelectionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftSelectionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)


def driftPointSlice (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (p : PT)
    (ρ a₁ a₂ δ : ℝ) (E : Set (ℕ → Ω)) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a₁ a₂ 0 δ ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → z ∉ E → d.DeepVacant hk hi z p.2 →
      ‖Reading.report (d.site hk).positive (Move.current d hk (hi.trans hk) X z) p‖ ≤
        scaling w A (r₀) X * ‖Y z‖

theorem driftPoint_slice {hk : k ≤ endIndex} {hi : i ≤ k} {p : PT}
    (g : Regime C N θ) (hne : dist p.1 p.2 ≤ A^2*rad k)
    (h : d.DriftPointOffer hk hi X p.2 ρ a₁ a₂ ε)
    (h' : Clearing.driftPointWatched d hk hi X p.2 E ρ a₁ a₂ ε) :
    d.driftPointSlice hk hi X p ρ (2*a₁) (2*a₂) (2*ε) E := by
  obtain ⟨Y,hY,hy⟩ := h
  obtain ⟨Z,hZ,hz⟩ := h'
  refine ⟨_,hY.joinTwo hZ,?_⟩
  filter_upwards [hy,hz] with z h₁ h₂ hs he hv
  have hs' := restart_safer (h₀) (d.level_le hk hi g) hs
  rw [d.driftOld_report]
  refine (norm_sub_le _ _).trans ((add_le_add (h₁ hs' hv.small p hne rfl)
    (h₂ hs he hv p rfl)).trans ?_)
  rw [←mul_add,Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y z‖+‖Z z‖)]

def driftEarlyMajor (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ)
    (p : PT) (ρ a₁ a₂ : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F a₁ a₂ (ε₀) ∧ Bound ν₀ 128 Q (Real.exp (-17*A)) ∧
    ∀ᵐ z ∂d.pointLaw k, z ∉ E → ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (Move.current d hj (hi.trans hk) X z) p‖ ≤
        scaling w A (r₀) X*(‖F (Pieces.project W z)‖+‖Q z‖)

theorem driftPoint_select {S : Finset ℕ} (g : Regime C N θ)
    (hk : k ≤ endIndex) (hj : j ≤ endIndex) (hkj : k ≤ j) (p : PT)
    (hS : ∀ i ∈ S, lo ≤ i ∧ i ≤ k)
    (hp : ∀ z ∉ E, ∃ i ∈ S, ∃ hi : i ≤ k, d.DeepVacant hk hi z p.2)
    (hh : ∀ i, ∀ h : i ∈ S, d.driftPointSlice hk (hS i h).2 X p ρ a₁ a₂ ε E)
    {b₁ b₂ : ℝ} (h₁ : S.card*a₁ ≤ b₁) (h₂ : S.card*a₂ ≤ b₂)
    (h₃ : S.card*ε ≤ Real.exp (-17*A)) :
    d.driftEarlyMajor hk hj X lo p ρ b₁ b₂ E := by
  classical
  unfold driftPointSlice at hh
  choose! Y hY hz using hh
  have hh := Allowance.finite_window S Y hY
  rw [mul_zero] at hh
  obtain ⟨F,Q,hF,hQ,hm⟩ := hh.mono h₁ h₂ (Real.exp_pos _).le h₃
  refine ⟨F,Q,hF,hQ,?_⟩
  have hsafe : ∀ᵐ z ∂d.pointLaw j, z ∈ (h₀).safe (ind k) :=
    (ae_restrict_mem ((h₀).safe_meas (d.restart_level_open hj).le)).mono
      (fun _ hz => restart_safer (h₀) (d.level_le hj hkj g) hz)
  have he := (ae_ball_iff S.countable_toSet).mpr hz
  filter_upwards [hsafe,ae_restrict_of_ae he,ae_restrict_of_ae hm] with z hs hz hm
  intro h
  obtain ⟨i,hi,hik,hv⟩ := hp z h
  refine ⟨i,(hS i hi).1,hik.trans hkj,(hz i hi hs h hv).trans ?_⟩
  have hl := Finset.single_le_sum (f:=fun r => ‖Y r z‖) (fun _ _ => norm_nonneg _) hi
  exact mul_le_mul_of_nonneg_left (hl.trans ((Real.le_norm_self _).trans hm))
    (Shot.factor_pos A (r₀) w.2.1.2.1 X).le

private theorem driftPoint_split_price (hA : 4 ≤ A) :
    Real.exp (-17*A) + Real.exp (-17*A) ≤ Real.exp (-16*A)/2 := by
  have hh : 4 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  rw [show -16*A = -17*A+A by ring,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (-17*A)).le]

theorem driftPoint_paid (g : Regime C N θ) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hkj : k ≤ j) (hlo : lo ≤ k) (p : PT) (hres : d.DriftReserve)
    (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A)))
    (h : d.driftEarlyMajor hk hj X lo p ρ a₁ a₂ E) {F : Set (ℕ → Ω)} {b : ℝ} (hb : a₂ ≤ b) :
    d.driftOldMajor hk hj X lo p ρ a₁ b F := by
  obtain ⟨G,Q,hG,hQ,hh⟩ := h
  obtain ⟨hp⟩ := d.driftPanel hres hk X
  have hq : Bound ν₀ 128 (E.indicator (hp.read p)) (Real.exp (-17*A)) := by
    refine (((hp.high p).short E he).indicator hm).mono ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [(F₀.pinned rₛ).pos]
  let Z z := ‖Q z‖ + ‖E.indicator (hp.read p) z‖
  refine ⟨G,Z,hG.mono le_rfl hb le_rfl,(hQ.norm.add hq.norm (by decide)).mono
    (driftPoint_split_price (by linarith only [(F₀.pinned rₛ).large])),?_⟩
  have hsafe : ∀ᵐ z ∂d.pointLaw j, z ∈ (h₀).safe (ind k) :=
    (ae_restrict_mem ((h₀).safe_meas (d.restart_level_open hj).le)).mono
      (fun _ hz => restart_safer (h₀) (d.level_le hj hkj g) hz)
  have hσ : 0 < (σ₀) := Shot.factor_pos _ _ _ _
  filter_upwards [hh,hsafe,ae_restrict_of_ae hp.actual] with z hz hs hh'
  intro _
  have hZ : 0 ≤ Z z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hZ]
  by_cases h : z ∈ E
  · refine ⟨k,hlo,hkj,?_⟩
    have hu : ‖Reading.report (d.site hk).positive (Move.current d hk hk X z) p‖/(σ₀) ≤ Z z := by
      unfold Z
      rw [indicator_of_mem h,hh' p,indicator_of_mem hs]
      exact (Real.le_norm_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp (hu.trans (le_add_of_nonneg_left (norm_nonneg _)))
  obtain ⟨i,hi,hi',hv⟩ := hz h
  exact ⟨i,hi,hi',hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _))) hσ.le)⟩

theorem driftPoint_remote (g : Regime C N θ) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hkj : k ≤ j) (hlo : lo ≤ k) (p : PT) (ha : 0 ≤ a₁) (hb : 0 ≤ a₂)
    (h : ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp (-17*A)) ∧
      ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) →
        ‖Reading.report (d.site hk).positive (Move.current d hk hk X z) p‖ ≤ (σ₀)*‖Z z‖) :
    d.driftOldMajor hk hj X lo p ρ a₁ a₂ E := by
  obtain ⟨Z,hZ,hz⟩ := h
  have ht := driftPoint_split_price (by linarith only [(F₀.pinned rₛ).large] : 4 ≤ A)
  refine ⟨_,Z,(RawMajor.zero W ρ 128).mono ha hb (Real.exp_pos _).le,
    hZ.mono ((le_add_of_nonneg_left (Real.exp_pos _).le).trans ht),?_⟩
  have hsafe : ∀ᵐ z ∂d.pointLaw j, z ∈ (h₀).safe (ind k) :=
    (ae_restrict_mem ((h₀).safe_meas (d.restart_level_open hj).le)).mono
      (fun _ hz => restart_safer (h₀) (d.level_le hj hkj g) hz)
  filter_upwards [hsafe,ae_restrict_of_ae hz] with z hs hz
  intro _
  refine ⟨k,hlo,hkj,?_⟩
  rw [norm_zero,zero_add]
  exact hz hs

open Clearing
variable {d} in
theorem Clearing.driftPointWatched.mono {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus}
    {a b e a' b' e' : ℝ} (h : driftPointWatched d hk hi X x E ρ a b e)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') :
    driftPointWatched d hk hi X x E ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩

theorem driftPoint_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (f n r : ℕ)
    (hη : historyExponent m+87 ≤ η) (hsep : 2 ≤ θ*r) (hf : 4*pointLag θ n r+3 ≤ f) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {w : Input}
      (d : Board (F₀.pinned rₛ) w N θ M) {C C₀ : ℝ} {j k l L a : ℕ} (hj : j < Tangent.Radii.count N A θ)
      (_hl : l ∈ between (F₀.pinned rₛ) N θ j) (_hjk : j ≤ k) (hkj : k ≤ j+1),
      Regime C₀ N θ → pointLag θ n r ≤ j → pointLag θ n r ≤ a →
      pointPower f n (pointLag θ n r) ≤ a - pointLag θ n r →
      d.SensorLine → d.DecisionSignals → ∀ {ε D κ : ℝ}, 0 ≤ ε →
      FrozenWindow (F₀.pinned rₛ) f n 1 K η C ε D κ L →
      ∀ {E : Set (ℕ → Ω)}, (∀ z ∉ E, Cloud.CompactPast (F₀.pinned rₛ).grid (fun r =>
        d.room.self_of_nhds.frozenMask r z) (level (F₀.pinned rₛ) N θ (j+1)) n f A) →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H →
        (∀ i, j-pointLag θ n r ≤ i → i ≤ j → (shapeSensor d.room d.fit d.small (upperValue d)).rows.D i X ≤ A^(pointLag θ n r)*H) → d.driftSlotReady X →
        ∀ p : PT, dist p.1 p.2 ≤ A^2*Tangent.Radii.radius N A θ k →
        d.driftEarlyMajor (hkj.trans hj) (k:=j+1) hj X (j-a) p (sensorRadius (F₀.pinned rₛ) l)
          (A^(a+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X)
          (Real.exp ((historyExponent m+44)*A)) E := by
  obtain ⟨D,γ,hD,hγ,hw⟩ := Room.warm_half_legs q
  let Q := Multiply q m D
  have hQ : 0 ≤ Q := by
    have h₁ := q.setup.nonneg
    have h₂ := responseGain_nonneg m
    have h₃ := q.setup.loss.pos
    unfold Q Multiply
    positivity
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hc := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(1:ℕ)) (1:ℝ)
    zero_lt_one).const_mul q.setup.loss.K
  rw [mul_zero] at hc
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((charges (D:=D) f n hQ hγ hη).and hr).and
      ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))).and
       (hc.eventually (ge_mem_nhds zero_lt_one))))
  filter_upwards [driftPoint_offer_uniform W φ ψ m B M (4*pointLag θ n r),driftProportional W φ ψ m B (4*pointLag θ n r),
    eventually_ge_atTop (1024:ℝ),eventually_ge_atTop ((pointLag θ n r:ℝ)+1),
    eventually_ge_atTop (M+1),eventually_ge_atTop T,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
      with N hoff hc hN hn hm ht hlog A F₀ rₛ w d C C₀ j k l L a hj hl hjk hkj g hlag hlag' hpower
        hd hs ε D' κ he hp E hE X H hH hscale hready p hnear
  let v := pointLag θ n r
  let S := pointChoices θ n r k
  let σ := scaling w A (Tangent.Radii.radius N A θ 0) X
  have ha := (F₀.pinned rₛ).pos
  have ha' := hN.trans d.fit.low
  have hσ : 0 < σ := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hcard : (S.card:ℝ) ≤ A :=
    (Nat.cast_le.mpr (point_card θ n r k)).trans
      (by rw [Nat.cast_add,Nat.cast_one]; exact hn.trans d.fit.low)
  obtain ⟨⟨hfee,hsize⟩,hβ,hg⟩ := hT A (ht.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at hsize
  change q.setup.loss.K*(A^((1:ℕ):ℝ)*Real.exp (-1*A)) ≤ 1 at hg
  rw [Real.rpow_natCast,pow_one,neg_one_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hg
  have hk := hkj.trans hj
  have h₄ : 4 ≤ A := by linarith only [ha']
  have h₅ : 4 ≤ N := by linarith only [hN]
  obtain ⟨hsl,_,_⟩ := d.restart_cube hk (by linarith only [ha']) (hm.trans d.fit.low)
    (hsize.trans (by norm_num))
  obtain ⟨h₁,h₂,h₃,h₆⟩ := hfee zero_le_one (by linarith only [ha'] : 1 ≤ A)
  rw [one_mul] at h₂ h₃ h₆
  have hH' : 0 ≤ A^v*H := by positivity
  have hbase := point_charges (L:=historyExponent m) h₄ hσ hH' le_rfl h₁ h₂ hcard hpower
  have hchg := hbase.2.2.1
  rw [←mul_assoc (A^(a-pointLag θ n r+13)) (A^v) H,←pow_add,show a-pointLag θ n r+13+v=a+13 by unfold v;omega] at hchg
  have hchoice := d.point_choices g hk hj hkj hs h₅ hsep (d.expanded_small hk hsize)
    (hlag.trans hjk) (by omega : 4*pointLag θ n r+1 ≤ f) hE p
  have hset (i : ℕ) (hi : i ∈ S) : j-a ≤ i ∧ i ≤ k := by
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_Icc.mp hi
    omega
  refine d.driftPoint_select g hk hj hkj p hset hchoice ?_ hchg hbase.2.2.2.1 hbase.2.2.2.2
  intro i hi
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  have hstart : pdepth θ 32+2 ≤ j := (Nat.le_add_right _ _).trans hlag
  have hi' : i < k := by omega
  have hi₀ := (hset i hi).2
  have hstep : k ≤ i+v := by unfold v;omega
  obtain ⟨b⟩ := d.clearing g (hk:=hk) (i:=i) hi'
  obtain ⟨hb,hra⟩ := d.slot_compare g hk hi₀ hi' hstep
  obtain ⟨hpos,_⟩ := d.slot_spacing g hj hl le_rfl h₅ (by omega : i+(pdepth θ 32+1) ≤ j)
  obtain ⟨hρ,hρ'⟩ := d.slot_sensor_size hj hl
  obtain ⟨hu,hv⟩ := hready.2 i (hi₀.trans hk)
  have hpr := hv _ hpos
  have hwidth := d.next_width g hj hl hkj
  have hw' : A^2*(A^2*Tangent.Radii.radius N A θ k) ≤ A^25*(sensorRadius (F₀.pinned rₛ) l/4) :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (mul_nonneg (sq_nonneg _) (d.fit.pos hk).le) (by norm_num : (1:ℝ) ≤ 256))
      (sq_nonneg A)).trans hwidth
  have h₀' := point_charges (L:=historyExponent m) h₄ hσ hH'
    (hscale i (by omega) (by omega)) h₁ h₂ hcard hpower
  refine d.driftPoint_slice g hnear ((hoff d hk hi₀ X (d.level_le hk hi₀ g) hready.1 hb hra hpr
    hρ hρ' hu hw' p.2).mono h₀'.1 (Real.exp_le_exp.mpr (by linarith only [ha]))
      (Real.exp_le_exp.mpr (by linarith only [ha]))) ?_
  have hratio := (div_le_iff₀ (d.site (hi₀.trans hk)).positive).mp hra
  rw [d.site_time] at hratio
  let site := (F₀.pinned rₛ).scheduled d.fit d.small hk
  have hc' (z) (hz : z ∉ E) : Cloud.CompactPast (F₀.pinned rₛ).grid (fun r =>
      d.room.self_of_nhds.frozenMask r z) (level (F₀.pinned rₛ) N θ k) n f A :=
    fun u hu => hE z hz u (hu.trans (d.level_le hj hkj g))
  have hq := b.driftPoint_charge hd hs X g (by linarith only [ha'])
    (hratio.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [ha'] : 1 ≤ A)
        (by unfold v;omega : 4*v ≤ f)) (d.site _).positive.le))
    he zero_le_one hp hc' hD hγ
    (hw d.room.self_of_nhds site.bound site.arc hsl)
    (hw d.room.self_of_nhds b.open_cut.le ((F₀.pinned rₛ).grid.arc_right b.cut) (b.slender hsl))
    hready.1 hβ hlog ((F₀.pinned rₛ).grid.count.trans hg)
    (hc d b X hready.1 hra hpr hρ hρ' hu hwidth p.2)
  exact hq.mono h₀'.2.1 h₃ h₆


end Board
end Gauge
end Critical.Shield.Method.Vary
end
