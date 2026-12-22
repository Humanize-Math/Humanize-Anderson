import Critical.SpatialRestartOrbitFrostParticle
import Critical.TangentDuoMove
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostJointEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

open Channel Board Shot Shot.Backheat Room Even Cubic.Warm Spatial Alarm.OffBall
open scoped ENNReal
namespace Room
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2
local instance orbitFrostEnergySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitFrostEnergyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {l : ℕ} {S η C : ℝ}

variable (h : s.Room w)

def FrostEnergy (a : Contact (ℕ → Ω) β) (l : ℕ) (η c : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(c+16)*A)) ∧
    ∀ᵐ z ∂(ν₀).restrict (h.safe l), z ∉ E → ∀ p : Ends,
      ‖h.heatLine a l z (Shot.frostPulse a) p‖ ≤ Real.exp (A^η)/a.S^3 ∧
      ‖h.heatLine a l z (Shot.normalPulse a) p‖ ≤ Real.exp (A^η)/a.S^3

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem frost_energy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Clipping W φ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        t < -β*A → Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        h.FrostEnergy (h.contact hl ht) l η (frozenExponent q m.H K) := by
  obtain ⟨he,hsoft⟩ := Room.joint_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) hc hT hh hδ hβ
  have hw := Room.joint_heat W φ m hB family hsoft hT hh hδ hβ
  have hv := Room.dual_fixed W φ q hB m.H zero_lt_one K (m:=m)
    rfl hK hloc family he hsoft hT hh hδ hβ
  filter_upwards [hw,hv] with R hw hv
  filter_upwards [hw,hv] with J hw hv
  intro η hη hη'
  have hη₀ : 0 < η/2 := by positivity
  let C := max frostConst pulseConst
  have hC : 0 ≤ C := frost_const_nonneg.trans (le_max_left _ _)
  filter_upwards [hw hη₀ hC,hv hη₀ (by linarith only [hη,hη']),
    dual_line_price q (show 0 < 4*η by positivity)] with A hw hv hc
  intro s x h l hl t ht ht' hx hr
  have hSt : Through (s.rolling A x) P t R := by
    apply (s.through s x le_rfl rfl ht').mpr
    exact fun i hi t ht₀ ht₁ => hr i hi t ht₀ (ht₁.trans ht'.le)
  have he := hw h
  simp only [neg_neg] at he
  obtain ⟨E,hE,hm,hy⟩ := he s hl ht le_rfl trivial ht' hx hSt
  obtain ⟨hagr,hsafe,hn⟩ := hs h hl
  obtain ⟨F,hF,hf,hp⟩ := hv h hl hx (ht.1.trans_lt ht') hagr hr
  have hY : 0 ≤ frozenExponent q m.H K := by linarith only [slot_exponent m K]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hm hf).trans (clip_pulse_pair hY (by linarith only [s.large]))),?_⟩
  let a := h.contact hl ht
  have hA := s.pos
  have hu : a.S ≤ 1 := h.observation_time hl ht
  have hs₀ := a.positive
  have h₁ : 1 ≤ Real.exp (A^(η/2)) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ := hc ((Nat.cast_le.mpr hl).trans s.grid.count)
  rw [show 4*η/8 = η/2 by ring, show 4*η/4 = η by ring] at h₂
  have hq := hp (coord (s.grid.firstFace (-β*A)+1)) (coord_le _)
  filter_upwards [ae_restrict_mem (h.safe_meas hl),ae_restrict_of_ae hq] with z hz hz' hnot p
  rw [hsafe] at hz'
  have ha := hy z (fun h => hnot (.inl h))
  have hb := hz' (fun h => hnot (.inr h)) hz
  have hlim := div_le_div_of_nonneg_right h₂ (pow_nonneg hs₀.le 3)
  constructor
  · have hx : HeatPower a z (Real.exp (A^(η/2))) frostConst :=
      fun f hf hp => ha f (hf.trans (le_max_left _ _)) (hp.mono fun _ hy =>
        hy.trans (div_le_div_of_nonneg_right (le_max_left _ _) hs₀.le))
    exact (h.heatLine_bound a (Shot.frostPulse a) p z hb h₁ hx
      (frost_particle_bound a hu) (frost_particle_sup a hu) (hn _ z)).trans hlim
  · have hx : HeatPower a z (Real.exp (A^(η/2))) pulseConst :=
      fun f hf hp => ha f (hf.trans (le_max_right _ _)) (hp.mono fun _ hy =>
        hy.trans (div_le_div_of_nonneg_right (le_max_right _ _) hs₀.le))
    exact (h.heatLine_bound a (Shot.normalPulse a) p z hb h₁ hx
      (pulse_particle_bound a hu) (pulse_particle_sup a hu) (hn _ z)).trans hlim
end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostRollFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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



variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
variable {ξ : ℝ}
local notation "η₁" => (ξ/100000)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}

structure FrostRoll (X : Column) (v : Input) (N H ε d ξ : ℝ) : Prop where
  read : ∀ {i k : ℕ}, i ≤ k → k ≤ endIndex →
    (∀ j ∈ Ico i k, b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H) →
    ∀ {y : ℝ}, y < -β*A → y ≤ rtime i+(d+1)*Real.log A →
    ∀ r : s.Shot y,
      (b.observedDepth k X r ≤ A*H →
        b.observedDepth i X r ≤ Real.exp (ε*N^((ξ/100000)/2))/2*H) ∧
      (b.observedDepth i X r ≤ Real.exp (ε*N^((ξ/100000)/2))/2*H →
        b.observedDepth k X r ≤ Real.exp (ε*N^((ξ/100000)/2))*H)
  live : ∀ {i k : ℕ}, i ≤ k → k ≤ endIndex →
    (∀ j ∈ Ico i k, b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H) →
    ∀ {t : ℝ}, t < -β*A → t ≤ rtime i+(d+1)*Real.log A →
    ∀ {l : ℕ} (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends),
    let a := Shot.factor A (r₀) x.2.1 X
    Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.frostLive hl.le ht v ((b.terminalMotion i X).response l) a p)
      (Real.exp (β*A/256)*H/(radiusTime t)^3) →
    Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p)
      (Real.exp (β*A/128)*H/(radiusTime t)^3)


local notation "η₀" => ((η₁)/8)

theorem frost_scales {ε β : ℝ} (hξ : 0 < ξ) (hu₀ : ξ ≤ 1) (hε : 0 < ε) (hβ : 0 < β) (L : ℝ) (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
      let P := (Real.exp (A^(η₀)) + 11*L^2)*A^o
      A+P ≤ Real.exp (ε*N^((ξ/100000)/2))/2 ∧
        Real.exp (β*A/256)+P ≤ Real.exp (β*A/128) := by
  have hη : 0 < (η₀) := by linarith only [hξ]
  have hη' : 0 < (η₁)/2-(η₀) := by linarith only [hξ]
  have hη'' : 0 < 1-(η₀) := by linarith only [hu₀]
  have hg := ((isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.const_mul (o:ℝ))
  have hg' := (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero
  rw [mul_zero] at hg
  obtain ⟨A₀,h₀⟩ := eventually_atTop.1 ((hg.eventually (ge_mem_nhds zero_lt_one)).and
    ((hg'.eventually (ge_mem_nhds zero_lt_one)).and
      (((tendsto_rpow_atTop hη'').eventually (eventually_ge_atTop (1280/β))).and
        ((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hη)).eventually
          (eventually_ge_atTop (max 4 (11*L^2)))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hη').eventually (eventually_ge_atTop (10/ε))]
    with N hn hn' hd A hA hu
  let E := Real.exp (A^(η₀))
  have hN : 0 < N := zero_lt_one.trans_le hn'
  have ha := hN.trans_le hA
  have hay : 0 < A^(η₀) := by positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h₀ A (hn.trans hA)
  change max 4 (11*L^2) ≤ E at h₄
  have hE := (le_max_left _ _).trans h₄
  have h₅ := (le_max_right _ _).trans h₄
  have h₆ : A^o ≤ E := by
    change (o:ℝ) * (Real.log A / A^(η₀)) ≤ 1 at h₁
    rw [← mul_div_assoc,div_le_iff₀ hay, one_mul] at h₁
    unfold E
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha, mul_comm, Real.exp_le_exp]
    exact h₁
  have h₇ : A ≤ E := by
    change Real.log A / A^(η₀) ≤ 1 at h₂
    exact (Real.log_le_iff_le_exp ha).mp (by simpa only [one_mul] using (div_le_iff₀ hay).mp h₂)
  have h₈ : 5*A^(η₀) ≤ ε*N^((ξ/100000)/2) := by
    have hc : (2:ℝ)^(η₀) ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith only [hu₀] : (η₀) ≤ 1))
    have ht := (div_le_iff₀ hε).mp hd
    have hb : A^(η₀) ≤ 2*N^(η₀) := by
      refine (Real.rpow_le_rpow ha.le hu hη.le).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN.le]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [show (η₁)/2 = (η₀)+((η₁)/2-(η₀)) by ring,Real.rpow_add hN]
    linarith only [hb,mul_le_mul_of_nonneg_left ht (show 0 ≤ N^(η₀) by positivity)]
  have h₉ : 5*A^(η₀) ≤ β*A/256 := by
    have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀ hβ).mp h₃) hay.le
    rw [←mul_assoc, ← Real.rpow_add ha, show (η₀)+(1-(η₀)) = 1 by ring, Real.rpow_one] at ht
    linarith only [ht]
  intro P
  have hE₀ := ha.trans_le h₇
  have he : 8*E^2 ≤ E^5 := by
    have hm : 8 ≤ E^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hE 3
      linarith
    calc
      _ ≤ E^3*E^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = _ := by ring
  have hP : P ≤ 2*E^2 := by
    refine le_trans (b:=(E+E)*E) ?_ (by exact le_of_eq (by ring))
    exact mul_le_mul (add_le_add le_rfl h₅) h₆ (by positivity) (by positivity)
  have heq : E^5 = Real.exp (5*A^(η₀)) := by
    unfold E
    rw [← Real.exp_nat_mul]
    norm_num
  constructor
  · have hf : E ≤ E^2 := by nlinarith only [hE]
    linarith only [he,hP,hf,h₇,heq,Real.exp_le_exp.mpr h₈,sq_nonneg E]
  · have hf : E^5 ≤ Real.exp (β*A/256) := heq.le.trans (Real.exp_le_exp.mpr h₉)
    have hq : 2 ≤ Real.exp (β*A/256) := by linarith only [he,hf,hE, sq_nonneg (E-1)]
    rw [show β*A/128 = β*A/256+β*A/256 by ring, Real.exp_add]
    nlinarith only [hq,he,hP,hf,sq_nonneg E]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostRotatedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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



variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
variable {ξ : ℝ}
local notation "η₁" => (ξ/100000)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}


open Shot
local notation "η₀" => ((η₁)/8)
local notation "π₁" => coord ((last)+1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem frost_eight {Z : Set (ℕ → Ω)} (hZ : MeasurableSet Z)
    {f : (ℕ → Ω) → ℂ} {a : ℝ} (hc : Capped ((ν₀).restrict Z) 128 f a) :
    Capped ((ν₀).restrict Z) 8 f a := by
  obtain ⟨Y,hY,hy⟩ := hc
  refine ⟨Y, ?_, hy⟩
  have hb := ((hY.indicator hZ).limit (by decide : 8 ≤ 128)).mono_measure
    (Measure.restrict_le_self (s:=Z))
  refine hb.major hY.measured ?_
  filter_upwards [ae_restrict_mem hZ] with z hz
  rw [Set.indicator_of_mem hz]

theorem roll_frozen (i k : ℕ) (X : Column) (v : Input) (r : s.Shot y)
    (hv : forward (r₀) x.2.1 X = v) (hH : 0 ≤ H) {P₀ : ℝ}
    (ha : A+P₀ ≤ Real.exp (ε*N^((η₁)/2))/2)
    (hd : let a := h₀.contact r.bound r.arc
          let F := normalPulse a
          ∀ p : Ends, Capped ((ν₀).restrict (h₀.safe (s.grid.firstFace y))) 128
            (fun z => ⟪a.G z (F p.1),b.terminalDelta i k X (s.grid.firstFace y) z (a.G z (F p.2))⟫_ℂ)
            (P₀*H/a.S^3)) :
    (b.observedDepth k X r ≤ A*H →
      b.observedDepth i X r ≤ Real.exp (ε*N^((η₁)/2))/2*H) ∧
    (b.observedDepth i X r ≤ Real.exp (ε*N^((η₁)/2))/2*H →
      b.observedDepth k X r ≤ Real.exp (ε*N^((η₁)/2))*H) := by
  let a := h₀.contact r.bound r.arc
  let F := normalPulse a
  let Z := h₀.safe (s.grid.firstFace y)
  let Y := fun j (p : Ends) (z : ℕ → Ω) =>
    Reading.report a.positive (b.earlierMark j X v (Shot.factor A (r₀) x.2.1 X) r z) p
  have hs := a.positive
  have hj (p : Ends) : Capped ((ν₀).restrict Z) 128 (fun z => Y k p z - Y i p z) (P₀*H) := by
    have hu := (hd p).weighted (g:=fun z => Y k p z - Y i p z) (pow_nonneg hs.le 3)
    refine (hu ?_).mono ?_
    swap
    · change a.S^3*(P₀*H/a.S^3) ≤ P₀*H
      rw [mul_div_cancel₀ _ (pow_ne_zero 3 hs.ne')]
    refine .of_forall fun z => ?_
    have he := b.terminal_report_delta i k X v r p z
    change Y k p z - Y i p z = -(((a.S^3:ℝ):ℂ)*
      ⟪a.G z (F p.1),b.terminalDelta i k X (s.grid.firstFace y) z (a.G z (F p.2))⟫_ℂ) at he
    change ‖Y k p z - Y i p z‖ ≤ a.S^3 * ‖⟪a.G z (F p.1),
      b.terminalDelta i k X (s.grid.firstFace y) z (a.G z (F p.2))⟫_ℂ‖
    rw [he,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hs.le 3)]
  have hp := s.pos
  have hb := mul_le_mul_of_nonneg_right ha hH
  constructor
  · intro hm
    apply (b.observedDepth_iff i X r hv (by positivity)).mpr
    intro p
    have h₁ := (b.observedDepth_iff k X r hv (Y:=A*H) (by positivity)).mp hm p
    refine ((h₁.sub (hj p) (by decide)).major ?_).mono (by linarith only [hb])
    refine .of_forall fun z => ?_
    change ‖Y i p z‖ ≤ ‖Y k p z - (Y k p z - Y i p z)‖
    rw [sub_sub_cancel]
  · intro hm
    apply (b.observedDepth_iff k X r hv (by positivity)).mpr
    intro p
    have h₁ := (b.observedDepth_iff i X r hv (Y:=Real.exp (ε*N^((η₁)/2))/2*H) (by positivity)).mp hm p
    refine (((hj p).add h₁ (by decide)).major ?_).mono
      (by linarith only [hb,mul_nonneg hp.le hH])
    refine .of_forall fun z => ?_
    change ‖Y k p z‖ ≤ ‖Y k p z - Y i p z + Y i p z‖
    rw [sub_add_cancel]

theorem frost_live_delta (i k : ℕ) (X : Column) (v : Input)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) (z : ℕ → Ω) :
    let a := h₀.contact hl ht
    let F := Shot.frostPulse a
    h₀.frostLive hl ht v ((b.terminalMotion k X).response l) (Shot.factor A (r₀) x.2.1 X) p z -
      h₀.frostLive hl ht v ((b.terminalMotion i X).response l) (Shot.factor A (r₀) x.2.1 X) p z =
      -⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ := by
  intro a F
  have he : Shot.markedLeg a z v.2.1 (b.earlierJet k X v (Shot.factor A (r₀) x.2.1 X) l z) -
      Shot.markedLeg a z v.2.1 (b.earlierJet i X v (Shot.factor A (r₀) x.2.1 X) l z) = b.terminalDelta i k X l z * a.G z := by
    rw [Shot.markedLeg,Shot.markedLeg,add_sub_add_left_eq_sub,←sub_mul,b.earlier_delta]
  change -⟪a.G z (F p.1),Shot.markedLeg a z v.2.1 (b.earlierJet k X v (Shot.factor A (r₀) x.2.1 X) l z) (F p.2)⟫_ℂ -
    -⟪a.G z (F p.1),Shot.markedLeg a z v.2.1 (b.earlierJet i X v (Shot.factor A (r₀) x.2.1 X) l z) (F p.2)⟫_ℂ = _
  rw [show ∀ x y : ℂ, -x - -y = -(x-y) from fun x y => by abel,
    ←inner_sub_right, ←ContinuousLinearMap.sub_apply, he]
  rfl

theorem roll_frost (i k : ℕ) (X : Column) (v : Input)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) (hH : 0 ≤ H)
    {P₀ : ℝ} (ha : Real.exp (β*A/256)+P₀ ≤ Real.exp (β*A/128))
    (hd : let a := h₀.contact hl.le ht
          let F := frostPulse a
          Capped ((ν₀).restrict (h₀.safe l)) 128
            (fun z => ⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ)
            (P₀*H/a.S^3))
    (hi : Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.frostLive hl.le ht v ((b.terminalMotion i X).response l) (Shot.factor A (r₀) x.2.1 X) p)
      (Real.exp (β*A/256)*H/(radiusTime t)^3)) :
    Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.frostLive hl.le ht v ((b.terminalMotion k X).response l) (Shot.factor A (r₀) x.2.1 X) p)
      (Real.exp (β*A/128)*H/(radiusTime t)^3) := by
  let a := h₀.contact hl.le ht
  let F := frostPulse a
  have hs : a.S = radiusTime t := by change (Real.exp (- -t))^2 = (Real.exp t)^2;rw [neg_neg]
  have hb := frost_eight (h₀.safe_meas hl.le) hd
  refine ((hi.sub hb (by decide)).major ?_).mono ?_
  · refine .of_forall fun z => ?_
    let Y := fun j => h₀.frostLive hl.le ht v ((b.terminalMotion j X).response l) (Shot.factor A (r₀) x.2.1 X) p z
    let V := ⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ
    have he : Y k - Y i = -V := b.frost_live_delta i k X v hl.le ht p z
    change ‖Y k‖ ≤ ‖Y i - V‖
    rw [show Y k = Y i - V by rw [sub_eq_iff_eq_add.mp he]; abel]
  · change Real.exp (β*A/256)*H/(radiusTime t)^3 + P₀*H/a.S^3 ≤ _
    rw [hs, ← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hH)
      (pow_nonneg (a.positive.le.trans_eq hs) _)

end FlatBoard


end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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



variable {h : s.Room w} {D₀ : ℝ}


namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
variable {ξ : ℝ}
local notation "η₁" => (ξ/100000)
local notation "η₀" => ((η₁)/8)
open Alarm.OffBall Alarm.Selection Shot Room
theorem SensorSetup.frost_roll {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hd : DecisionJets W φ m B) (hξ : 0 < ξ) (hu₀ : ξ ≤ 1) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ d : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ᶠ N in atTop,
    ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
    ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)} {θ D₀ : ℝ}
      (b : FlatBoard h θ D₀), (-A,x,0) ∈ Plate β J A →
      x.2.1^2 * A ≤ 128 → Through (s.sample x) P (-β*A) (2*R) →
      1 ≤ θ*Real.log A → |D₀| ≤ A → ∀ {X : Column} {H : ℝ},
      0 ≤ H → ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (7*A)*H →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H →
      ∀ {v : Input}, forward (Tangent.Radii.radius A A θ 0) x.2.1 X = v →
      b.FrostRoll X v N H ε d ξ := by
  obtain ⟨L,γ,hL,hγ,hn⟩ := Room.warm_legs q
  obtain ⟨T,κ,hT₀,hκ,hm⟩ := Room.frost_legs q
  have hwidth : Gauge.sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have he := Room.frost_energy W φ m hB family K g.spatial_plus hT hh hδ hβ hd hwidth g.localized
  filter_upwards [g.terminal_hits hsc hB family hnorm hT hh hδ hβ hg,ht.eventually he]
    with R hhit he
  filter_upwards [hhit,ht.eventually he] with J hhit he
  intro d ε hε
  let D := d+1+3
  let o := 4*D+19+(1+13)+1
  obtain ⟨A₀,h₀⟩ := eventually_atTop.1
    ((hhit D).and ((he (η:=η₀) (by positivity) (by linarith only [hu₀])).and
      ((Room.coord_small (W:=W) (B:=B) φ m).and
        ((annularGain_large 64).and (annularGain_large 128)))))
  filter_upwards [FlatBoard.frost_scales hξ hu₀ hε q.beta L o,FlatBoard.frost_scales hξ hu₀ hε q.beta T o,
    eventually_ge_atTop A₀,eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (2*m.d.φ.radius),eventually_ge_atTop m.dependency,
    eventually_ge_atTop (24:ℝ),eventually_ge_atTop (2*Real.pi/β),
    (tendsto_id.const_mul_atTop hγ).eventually (eventually_ge_atTop (2*historyExponent m+60)),
    (tendsto_id.const_mul_atTop hκ).eventually (eventually_ge_atTop (2*historyExponent m+60))]
    with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  intro A hNA hAN s x h θ D₀ b hP hq hr hθ hD X H hH hv ht v hf
  obtain ⟨hp,he,hG,hg₁,hg₂⟩ := h₀ A (h₃.trans hNA)
  have hB' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hφ := h₄.trans hNA
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hprice : historyExponent m+23 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le]
  have hγ' := h₉.trans (mul_le_mul_of_nonneg_left hNA hγ.le)
  have hκ' := h₁₀.trans (mul_le_mul_of_nonneg_left hNA hκ.le)
  have hw : A ≤ -(-A,x,(0:State)).1 := (neg_neg A).ge
  have hg (t : ℝ) (hy : t < -β*A) : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ q.beta).mp (h₈.trans hNA)
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy,s.pos,q.beta]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy,Real.add_one_le_exp (-t)]
  have hit {i k : ℕ} (hk : k ≤ b.grid.part.count)
      (hs : ∀ j ∈ Set.Ico i k, b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H) :=
    hp b hP hq hr hθ hD hH hv ht (o:=1) (i:=i) hk (by simpa only [pow_one] using hs)
  constructor
  · intro i k hi hk hs y hy hm₀ r
    obtain ⟨E,hE,hE',hF⟩ := he h r.bound r.arc hy hB' hr
    refine b.roll_frozen i k X v r hf hH (h₁ hNA hAN).1 ?_
    intro a F p
    have hh : y ≤ b.grid.atTime i + ((d+1:ℕ):ℝ)*Real.log A := by simpa using hm₀
    exact b.terminal_power hd (normalPulse a) X hi r.bound r.arc hw hφ
      (h₅.trans hNA) (h₆.trans hNA) (h₇.trans hNA) hh (hG h heps _ _ r.bound) hg₁ hg₂ ht p
      hγ hL (hn h r.bound r.arc (hg y hy)) (hit hk hs p.2)
      hE hE' (Real.exp_pos (A^(η₀))).le (hF.mono fun _ hz hnot => (hz hnot p).2)
      hprice hγ'
  · intro i k hi hk hs t hy hm₀ l hl hu p a hleft
    obtain ⟨E,hE,hE',hF⟩ := he h hl.le hu hy hB' hr
    refine b.roll_frost i k X v hl hu p hH (h₂ hNA hAN).2 ?_ hleft
    intro a' F
    have hh : t ≤ b.grid.atTime i + ((d+1:ℕ):ℝ)*Real.log A := by simpa using hm₀
    have hleg (z : ℕ → Ω) (u : UnitTorus) :
        FlatBoard.TerminalLeg a' z (frostPulse a') u A T κ := by
      exact hm h hl.le hu (hg t hy) z u
    exact b.terminal_power hd (frostPulse a') X hi hl.le hu hw hφ
      (h₅.trans hNA) (h₆.trans hNA) (h₇.trans hNA) hh (hG h heps _ _ hl.le) hg₁ hg₂ ht p
      hκ hT₀ hleg (hit hk hs p.2)
      hE hE' (Real.exp_pos (A^(η₀))).le (hF.mono fun _ hz hnot => (hz hnot p).1)
      hprice hκ'

end Board
end Gauge
end Critical.Shield.Method.Vary
end
