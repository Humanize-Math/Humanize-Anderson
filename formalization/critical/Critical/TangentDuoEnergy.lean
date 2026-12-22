import Critical.TangentQuarticPlaced
import Critical.TangentQuarticLedger
import Critical.TangentDuoHeatLine
import Critical.TangentDuoProgram
import Critical.TangentQuarticSlope
import Critical.TangentThermalEnergySource

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoJointEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w)
local instance duoJointEnergySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoJointEnergyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small



open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}




theorem dual_fixed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) (h₀ : ℝ)
    {b : ℝ} (hb' : 0 < b) (K : ℝ) :
    let L := (4*(max 0 (sensor_exponent q h₀)+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb' K).choose_spec.choose
    ∀ {m : Method q.setup}, m.H = h₀ → L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B → Room.JointChain ζ₀ W φ m B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0))
          {k : ℕ}, k ≤ s.grid.k → Trajectory.Body.Safe β J A x → s.grid.logPoint k < -β*A →
          h.AgreesAt k → Through (s.sample x) P (-β*A) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → z ∈ h.frozenSafe k → h.EnergyBound π k (Real.exp (A^η)) z := by
  intro L m hh hm hp hf ζ₀ hc hsc hT hh' hδ hu
  subst h₀
  filter_upwards [dual_interior W φ q hb hb' K (le_max_left 0 (sensor_exponent q m.H)) hm hp hf hc hsc hT hh' hδ hu] with R hr
  filter_upwards [hr] with J hJ
  intro η hη hη'
  obtain ⟨n,γ,_,hγ,_,he⟩ := hJ hη
  let θ := max 0 (sensor_exponent q m.H)
  have hc' : historyExponent m + 22 ≤ θ := (sensor_exponent_eq m).ge.trans (le_max_right _ _)
  filter_upwards [he,Method.meshes hp q.setup,dual_ledger (W:=W) (B:=B) φ m K hη hη' hγ hc' n]
    with A ha hmesh hc₀ s x h k hk hx hy hy' hf'
  have hu := (ha h).2
  simp only [neg_neg] at hu
  have ht : Through (s.rolling A x) P (s.grid.logPoint k) R := by
    apply (s.through s x le_rfl rfl hy).mpr
    exact fun i hi t ht₀ ht₁ => hf' i hi t ht₀ (ht₁.trans hy.le)
  obtain ⟨E,hE,hp',ha'⟩ := hu s hk le_rfl trivial hy hx hy' ht
  have hK : RateProbes s K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb' y _)
      (hmesh s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  refine ⟨E,hE,hp',?_⟩
  intro H _ _ π hπ
  have hq : 1 ≤ Real.exp (2*γ*A)^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) s.pos.le))
  filter_upwards [hc₀ h (by change A ≤ - -A; rw [neg_neg]) hk hK hq π hπ] with z hz
  exact fun hv hx => hz (h.frozenSafe_good hx) (ha' z hv).active (ha' z hv).panels


end Room

open Channel Board Shot Shot.Backheat Room Even Cubic.Warm Spatial Alarm.OffBall
open scoped ENNReal
namespace Room
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2
local instance duoEnergySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoEnergyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {l : ℕ} {S η C : ℝ}

private theorem pair_scale (f g : H₀) (T : UnitTorusOperator) (hS : 0 < S)
    (hh : ‖⟪((S^2:ℝ):ℂ) • f,T (((S^2:ℝ):ℂ) • g)⟫_ℂ‖ ≤ C*S) :
    ‖⟪f,T g⟫_ℂ‖ ≤ C/S^3 := by
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  rw [le_div_iff₀ (pow_pos hS _)]
  exact le_of_mul_le_mul_right (by convert hh using 1;ring) hS

variable (h : s.Room w)

theorem heatLine_bound (a : Contact (ℕ → Ω) β) (F : UnitTorus → H₀)
    (p : Ends) (z : ℕ → Ω) {D : ℝ} (hE : h.EnergyBound (π₁) l C z)
    (hC : 1 ≤ C) (ha : HeatPower a z C D)
    (h₂ : ∀ x, ‖((a.S^2:ℝ):ℂ) • F x‖ ≤ D)
    (hu₀ : ∀ x, ∀ᵐ y ∂(volume : Measure UnitTorus), ‖(((a.S^2:ℝ):ℂ) • F x) y‖ ≤ D/a.S)
    (hm : h.frozenNoise (π₁) l z = h.jointRate (π₁) l z) :
    ‖h.heatLine a l z F p‖ ≤ dualPrice q l C C/a.S^3 := by
  have hs := a.positive
  have hM := q.setup.nonneg
  have hc := zero_le_one.trans hC
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by unfold dualPrice; positivity)
  intro u he
  have hg (x : UnitTorus) := ha _ (h₂ x) (hu₀ x)
  have hf := soft_pair hE hs hC hc (hg p.1) (hg p.2) he.le
  rw [hm,map_smul,map_smul] at hf
  exact pair_scale _ _ _ hs hf

/-- All spatial endpoints, and both resolutions used in the restarted
transport, have a common exceptional set. -/
def TerminalEnergy (a : Contact (ℕ → Ω) β) (l : ℕ) (η c : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(c+16)*A)) ∧
    ∀ᵐ z ∂(ν₀).restrict (h.safe l), z ∉ E → ∀ p : Ends,
      ‖h.heatLine a l z (Shot.markedSource a) p‖ ≤ Real.exp (A^η)/a.S^3 ∧
      ‖h.heatLine a l z (Shot.normalPulse a) p‖ ≤ Real.exp (A^η)/a.S^3

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem terminal_energy (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Clipping W φ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        t < -β*A → Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        h.TerminalEnergy (h.contact hl ht) l η (frozenExponent q m.H K) := by
  obtain ⟨he,hsoft⟩ := Room.joint_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) hc hT hh hδ hβ
  have hw := Room.joint_heat W φ m hB family hsoft hT hh hδ hβ
  have hv := Room.dual_fixed W φ q hB m.H zero_lt_one K (m:=m)
    rfl hK hloc family he hsoft hT hh hδ hβ
  filter_upwards [hw,hv] with R hw hv
  filter_upwards [hw,hv] with J hw hv
  intro η hη hη'
  have hη₀ : 0 < η/2 := by positivity
  let C := max heatConst pulseConst
  have hC : 0 ≤ C := heat_const_nonneg.trans (le_max_left _ _)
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
  · have hx : HeatPower a z (Real.exp (A^(η/2))) heatConst :=
      fun f hf hp => ha f (hf.trans (le_max_left _ _)) (hp.mono fun _ hy =>
        hy.trans (div_le_div_of_nonneg_right (le_max_left _ _) hs₀.le))
    exact (h.heatLine_bound a (Shot.markedSource a) p z hb h₁ hx
      (heat_particle_bound a hu) (heat_particle_sup a hu) (hn _ z)).trans hlim
  · have hx : HeatPower a z (Real.exp (A^(η/2))) pulseConst :=
      fun f hf hp => ha f (hf.trans (le_max_right _ _)) (hp.mono fun _ hy =>
        hy.trans (div_le_div_of_nonneg_right (le_max_right _ _) hs₀.le))
    exact (h.heatLine_bound a (Shot.normalPulse a) p z hb h₁ hx
      (pulse_particle_bound a hu) (pulse_particle_sup a hu) (hn _ z)).trans hlim
end Room
end Gauge
end Critical.Shield.Method.Vary
